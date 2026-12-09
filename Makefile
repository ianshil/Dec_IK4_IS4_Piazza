PROJECTS := Version2 Piazza_IS4
CHECKS := $(addprefix check-,$(PROJECTS))
CLEANS := $(addprefix clean-,$(PROJECTS))

Version2_namespace := IK4V2
Piazza_IS4_namespace := PiazzaIS4
SOURCES := $(shell sed -n '/\.v$$/p' _CoqProject)

# Select the sources beneath the directories mapped to this logical namespace.
project_flags = $(shell awk -v ns='$($*_namespace)' \
  '$$1 == "-Q" && ($$3 == ns || index($$3, ns ".") == 1)' _CoqProject)
project_dirs = $(filter theories/%,$(project_flags))
project_files = $(filter $(addsuffix /%,$(project_dirs)),$(SOURCES))

.PHONY: all check clean $(PROJECTS) $(CHECKS) $(CLEANS)

all: $(PROJECTS)

Makefile.rocq.%: _CoqProject Makefile
	rocq makefile $(project_flags) $(project_files) -docroot $* -o $@

$(PROJECTS): %: Makefile.rocq.%
	+$(MAKE) -f Makefile.rocq.$@ all

check: $(CHECKS)

$(CHECKS): check-%: %
	+$(MAKE) -f Makefile.rocq.$* validate

clean: $(CLEANS)

$(CLEANS): clean-%: Makefile.rocq.%
	+$(MAKE) -f Makefile.rocq.$* clean
