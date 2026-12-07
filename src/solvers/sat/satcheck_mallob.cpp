/*******************************************************************\

Module: Incremental SAT solving with Mallob (file JSON API)

\*******************************************************************/

#include "satcheck_mallob.h"

#include <util/exception_utils.h>
#include <util/invariant.h>

#include <chrono>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <thread>

#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

// The server is started by a script (IEKKE_MALLOB_SCRIPT) taking the API
// directory as its argument; it runs Mallob with incremental solvers and
// stops it on SIGTERM.
satcheck_mallobt::satcheck_mallobt(message_handlert &message_handler)
  : cnf_solvert(message_handler)
{
}

satcheck_mallobt::~satcheck_mallobt()
{
  if(server_pid > 0)
  {
    kill(server_pid, SIGTERM);
    int status;
    waitpid(server_pid, &status, 0);
  }
}

const std::string satcheck_mallobt::solver_text()
{
  return "Mallob (incremental)";
}

void satcheck_mallobt::start()
{
  const char *script = getenv("IEKKE_MALLOB_SCRIPT");
  if(script == nullptr)
    throw analysis_exceptiont("--mallob needs IEKKE_MALLOB_SCRIPT");
  char tmpl[] = "/tmp/iekke_mallob_XXXXXX";
  if(mkdtemp(tmpl) == nullptr)
    throw analysis_exceptiont("mallob: cannot create a directory");
  dir = std::string(tmpl) + "/api";
  if(por_from >= 0)
  {
    setenv("MALLOB_POR_FROM_CLAUSE", std::to_string(por_from).c_str(), 1);
    log.status() << "mallob: reduction suffix from clause " << por_from
                 << messaget::eom;
  }
  server_pid = fork();
  if(server_pid == 0)
  {
    execl("/bin/bash", "bash", script, dir.c_str(), (char *)nullptr);
    _exit(127);
  }
  const std::string in = dir + "/jobs.0/in";
  struct stat st;
  for(int i = 0; i < 1200 && stat(in.c_str(), &st) != 0; ++i)
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
  if(stat(in.c_str(), &st) != 0)
    throw analysis_exceptiont("mallob: server did not start");
}

void satcheck_mallobt::submit(const std::string &json)
{
  const std::string name = "r" + std::to_string(revision);
  const std::string tmp = dir + "/jobs.0/" + name + ".json";
  {
    std::ofstream out(tmp);
    out << json;
  }
  const std::string dst = dir + "/jobs.0/in/" + name + ".json";
  if(rename(tmp.c_str(), dst.c_str()) != 0)
    throw analysis_exceptiont("mallob: cannot submit " + name);
}

std::string satcheck_mallobt::wait_result(const std::string &name)
{
  const std::string path = dir + "/jobs.0/out/u." + name + ".json";
  struct stat st;
  while(stat(path.c_str(), &st) != 0)
  {
    int status;
    if(server_pid > 0 && waitpid(server_pid, &status, WNOHANG) == server_pid)
    {
      // reaped: never signal this pid again. The server may have written
      // the result just before exiting.
      server_pid = -1;
      if(stat(path.c_str(), &st) != 0)
        throw analysis_exceptiont("mallob: server exited without a result");
      break;
    }
    if(server_pid < 0)
      throw analysis_exceptiont("mallob: no server");
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
  }
  // the file may still be being written: read until it parses as complete
  for(;;)
  {
    std::ifstream f(path);
    std::stringstream ss;
    ss << f.rdbuf();
    std::string s = ss.str();
    if(s.find("\"user\"") != std::string::npos && s.rfind('}') != std::string::npos)
      return s;
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
  }
}

void satcheck_mallobt::lcnf(const bvt &bv)
{
  for(const auto &lit : bv)
  {
    if(lit.is_true())
      return;
    else if(!lit.is_false())
      INVARIANT(lit.var_no() < no_variables(), "reject out of bound variables");
  }
  const std::size_t before = pending.size();
  for(const auto &lit : bv)
    if(!lit.is_false())
      pending.push_back(lit.dimacs());
  if(pending.size() == before)
  {
    // Mallob aborts on an empty clause ("Empty clause at rev. 0"):
    // send the equivalent contradiction x1 and not x1.
    pending.push_back(1);
    pending.push_back(0);
    pending.push_back(-1);
    ++clauses_sent;
  }
  pending.push_back(0);
  ++clauses_sent;
  clause_counter++;
}

propt::resultt satcheck_mallobt::do_prop_solve()
{
  log.statistics() << (no_variables() - 1) << " variables, " << clause_counter
                   << " clauses" << messaget::eom;
  if(revision == 0)
    start();
  else if(server_pid < 0)
    throw analysis_exceptiont("mallob: server gone before revision " + std::to_string(revision));

  const std::string name = "r" + std::to_string(revision);
  std::string json = "{\"application\":\"SAT\",\"user\":\"u\",\"name\":\"" +
                     name + "\",\"priority\":1,\"incremental\":true,";
  if(revision > 0)
    json += "\"precursor\":\"u.r" + std::to_string(revision - 1) + "\",";
  json += "\"literals\":[";
  for(std::size_t i = 0; i < pending.size(); ++i)
  {
    if(i)
      json += ',';
    json += std::to_string(pending[i]);
  }
  json += "]}";
  pending.clear();
  submit(json);
  const std::string res = wait_result(name);
  ++revision;

  const auto rc = res.find("\"resultcode\":");
  if(rc == std::string::npos)
    throw analysis_exceptiont("mallob: no result code in " + name);
  const int code = std::atoi(res.c_str() + rc + 13);
  if(code == 20)
  {
    log.status() << "SAT checker: instance is UNSATISFIABLE" << messaget::eom;
    status = statust::UNSAT;
    return resultt::P_UNSATISFIABLE;
  }
  if(code != 10)
    throw analysis_exceptiont("mallob: unknown result for " + name);

  // "solution": [0, l1, l2, ...]: index i holds +i or -i
  model.assign(no_variables(), 0);
  const auto sp = res.find("\"solution\":");
  const auto lb = res.find('[', sp);
  const auto rb = res.find(']', lb);
  if(sp == std::string::npos || lb == std::string::npos || rb == std::string::npos)
    throw analysis_exceptiont("mallob: no model in " + name);
  const char *p = res.c_str() + lb + 1;
  const char *end = res.c_str() + rb;
  while(p < end)
  {
    char *next;
    const long v = std::strtol(p, &next, 10);
    if(next == p)
    {
      ++p;
      continue;
    }
    p = next;
    const long var = v < 0 ? -v : v;
    if(var > 0 && var < (long)model.size())
      model[var] = v > 0 ? 1 : -1;
  }
  log.status() << "SAT checker: instance is SATISFIABLE" << messaget::eom;
  status = statust::SAT;
  return resultt::P_SATISFIABLE;
}

tvt satcheck_mallobt::l_get(literalt a) const
{
  if(a.is_constant())
    return tvt(a.sign());
  if(a.var_no() >= model.size() || model[a.var_no()] == 0)
    return tvt(tvt::tv_enumt::TV_UNKNOWN);
  const bool v = model[a.var_no()] > 0;
  return tvt(a.sign() ? !v : v);
}

void satcheck_mallobt::set_assignment(literalt, bool)
{
  INVARIANT(false, "mallob: set_assignment is not supported");
}

void satcheck_mallobt::set_assumptions(const bvt &bv)
{
  for(const auto &a : bv)
    if(!a.is_true())
      throw analysis_exceptiont(
        "mallob: assumptions are not supported by the JSON API");
}

bool satcheck_mallobt::is_in_conflict(literalt) const
{
  INVARIANT(false, "mallob: is_in_conflict is not supported");
  return false;
}
