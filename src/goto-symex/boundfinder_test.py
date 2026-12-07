#! /usr/bin/python3
# Regression test for boundfinder.py.
#
#   python3 boundfinder_test.py
#
# Case "braceless": a thread whose only loop has no braces around its body
# (pthread-theta/unwind1-1.i: for (...) x++;) is not a straight-line block
# and gets no feedback model. Before the fix the search for its "{" raised
# ValueError and the tool gave no candidates for the task at all.
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import boundfinder

ok = True
for name, body in (("braceless", " int i; for (i = 0; i < 3; i++) x = x + 1; "),
                   ("braced", " int i; for (i = 0; i < 3; i++) { x = x + 1; } ")):
    try:
        model = boundfinder.thread_model("t", {"t": ("", body, None)}, {}, {"x": 0})
    except ValueError as err:
        print("FAIL %s: %s" % (name, err))
        ok = False
        continue
    want = name == "braced"
    if (model is not None) != want:
        print("FAIL %s: model %r" % (name, model))
        ok = False
    else:
        print("ok   %s: %s" % (name, "modelled" if want else "no model, no error"))
sys.exit(0 if ok else 1)
