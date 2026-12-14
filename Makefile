# Always run with nproc jobs by default. Can be overridden by the user.
MAKEFLAGS := --jobs=$(shell nproc)

ifeq ($(V),1)
E=@true
Q=
else
E=@echo
Q=@
MAKEFLAGS += -s
endif

# The GVT examples are built for one target platform at a time
# (examples/GVT/Platform.v): virt (QEMU virt, the S-mode femtokernel, the
# default) or fe310 (the U-mode femtokernel), e.g. `make GVT_PLATFORM=fe310`.
# The selected platform's Target.v is copied to examples/GVT/Target.v, and the
# other platform's kernel directory is left out of the build. Switching
# rebuilds everything above Target.v.
GVT_PLATFORM ?= virt
ifeq ($(GVT_PLATFORM),virt)
GVT_EXCLUDE := examples/GVT/StopButtonUMode/
else ifeq ($(GVT_PLATFORM),fe310)
GVT_EXCLUDE := examples/GVT/StopButtonSMode/
else
$(error GVT_PLATFORM must be virt or fe310, not '$(GVT_PLATFORM)')
endif
GVT_TARGET := examples/GVT/Target.v
GVT_PLATFORM_TARGET := examples/GVT/platform/$(GVT_PLATFORM)/Target.v

SRCS := $(shell egrep '^.*\.v$$' _CoqProject | grep -v '^#' | grep -v '^$(GVT_EXCLUDE)')
AUXS := $(join $(dir $(SRCS)), $(addprefix ., $(notdir $(SRCS:.v=.aux))))

.PHONY: FORCE coq clean summaxlen install uninstall vcstats pretty-timed make-pretty-timed-before make-pretty-timed-after print-pretty-timed-diff

coq: Makefile.coq
	$(E) "MAKE Makefile.coq"
	$(Q)$(MAKE) -f Makefile.coq

# The platform stamp changes only when GVT_PLATFORM does, so Target.v and
# the project file are only remade (and Coq only rebuilds) on a switch.
.gvt-platform: FORCE
	$(Q)echo $(GVT_PLATFORM) | cmp -s - $@ || echo $(GVT_PLATFORM) > $@

$(GVT_TARGET): .gvt-platform $(GVT_PLATFORM_TARGET)
	$(E) "GVT PLATFORM $(GVT_PLATFORM)"
	$(Q)cp $(GVT_PLATFORM_TARGET) $@

_CoqProject.build: _CoqProject .gvt-platform
	$(Q)grep -v '^$(GVT_EXCLUDE)' _CoqProject > $@

patch:
	$(Q) patch -p1 -N -r - < case_study/patches/RiscvPmp/duplicate_add.patch || true
	$(Q) patch -p1 -N -r - < case_study/patches/RiscvPmpBoundedInts/duplicate_add.patch || true
	$(Q) patch -p1 -N -r - < case_study/patches/MinimalCaps/duplicate_add.patch || true

unpatch:
	$(Q) patch -p1 -NR -r - < case_study/patches/RiscvPmp/duplicate_add.patch || true
	$(Q) patch -p1 -NR -r - < case_study/patches/RiscvPmpBoundedInts/duplicate_add.patch || true
	$(Q) patch -p1 -NR -r - < case_study/patches/MinimalCaps/duplicate_add.patch || true

Makefile.coq: _CoqProject.build Makefile $(SRCS)
	$(E) "COQ_MAKEFILE Makefile.coq"
	$(Q)coq_makefile -f _CoqProject.build -o Makefile.coq

clean: Makefile.coq
	$(Q)$(MAKE) -f Makefile.coq clean
	$(Q)rm -f $(AUXS)
	$(Q)rm -f Makefile.coq *.bak *.d *.glob *~ result*
	$(Q)rm -f _CoqProject.build .gvt-platform $(GVT_TARGET)

install uninstall vcstats pretty-timed make-pretty-timed-before make-pretty-timed-after print-pretty-timed-diff: Makefile.coq
	$(Q)$(MAKE) -f Makefile.coq $@

summaxlen: Makefile.coq
	$(Q)rm -f test/SumMaxLen.vo*
	$(Q)$(MAKE) -f Makefile.coq test/SumMaxLen.vo

linkedlist: Makefile.coq
	$(Q)rm -f test/LinkedList.vo*
	$(Q)$(MAKE) -f Makefile.coq test/LinkedList.vo

timings: Makefile.coq
	$(Q)rm -f case_study/MinimalCaps/Contracts/Verification.vo*
	$(Q)rm -f test/SumMaxLen.vo*
	$(Q)rm -f test/LinkedList.vo*
	$(Q)$(MAKE) -f Makefile.coq test/LinkedList.vo test/SumMaxLen.vo case_study/MinimalCaps/Contracts/Verification.vo | ts '%.s' | scripts/timing.sh

Makefile2.coq: _CoqProject.build Makefile $(SRCS) case_study/MinimalCaps/Shallow.v
	$(E) "COQ_MAKEFILE Makefile2.coq"
	$(Q)coq_makefile -f _CoqProject.build -o Makefile2.coq case_study/MinimalCaps/Shallow.v

minimalcaps: Makefile2.coq
	$(Q)rm -f case_study/MinimalCaps/Contracts/Statistics.vo*
	$(Q)$(MAKE) -f Makefile.coq case_study/MinimalCaps/Contracts/Statistics.vo
	$(Q)rm -f case_study/MinimalCaps/Shallow.vo*
	$(Q)echo "Getting the statistics for the shallow executor. This takes 5-10min on a modern desktop and uses ~12GB of RAM."
	$(Q)$(MAKE) -f Makefile2.coq case_study/MinimalCaps/Shallow.vo | tr -s '[:space:]' '[\n*]' | scripts/shallow.sh
