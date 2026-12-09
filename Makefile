.DEFAULT_GOAL := all
# Recursive builds share Rocq's dependency file. Each can still compile with -j.
.NOTPARALLEL:

PROJECTS := ik4 is4
CHECKS := $(addprefix check-,$(PROJECTS))
CLEANS := $(addprefix clean-,$(PROJECTS))

.PHONY: all check clean $(PROJECTS) $(CHECKS) $(CLEANS)

Makefile.rocq: _CoqProject Makefile
	rocq makefile -f _CoqProject -docroot Dec_IK4_IS4_Piazza -o $@

all clean: Makefile.rocq
	+$(MAKE) -f $< $@

check: Makefile.rocq
	+$(MAKE) -f $< validate

# The optional per-development targets use the same manifest and build rules.
ik4_namespaces := IK4|IS4Translation
is4_namespaces := IS4
sources := $(shell sed -n '/\.v$$/p' _CoqProject)
project_patterns = $(shell awk \
	'$$1 == "-Q" && $$3 ~ /^($($*_namespaces))([.]|$$)/ {print $$2 "/%"}' _CoqProject)
project_sources = $(filter $(project_patterns),$(sources))

$(PROJECTS): %: Makefile.rocq
	+$(MAKE) -f $< VFILES="$(project_sources)" all

$(CHECKS): check-%: Makefile.rocq
	+$(MAKE) -f $< VFILES="$(project_sources)" validate

$(CLEANS): clean-%: Makefile.rocq
	+$(MAKE) -f $< VFILES="$(project_sources)" clean
