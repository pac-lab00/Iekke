default: tests.log

test:
	@../test.pl -c "env LAZYPO_CHECK_AFTER=1 cbmc"

tests.log: ../test.pl
	@../test.pl -c "env LAZYPO_CHECK_AFTER=1 cbmc"

clean:
	find -name '*.out' -execdir $(RM) '{}' \;
	$(RM) tests.log
