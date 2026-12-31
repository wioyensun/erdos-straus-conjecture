CC      ?= gcc
CFLAGS  ?= -O3 -Wall -Wextra -pthread
LDFLAGS ?= -lm
BINDIR  ?= ../../archive_runtime/bin

ifeq ($(OS),Windows_NT)
  EXE := .exe
  MKDIR_P = powershell -NoProfile -Command "New-Item -ItemType Directory -Force -Path '$(BINDIR)' | Out-Null"
  RM_RF   = powershell -NoProfile -Command "Remove-Item -Force -ErrorAction SilentlyContinue"
else
  EXE :=
  MKDIR_P = mkdir -p "$(BINDIR)"
  RM_RF   = rm -f
endif

TARGETS := \
	stage14_g8_1e18_engine \
	build_g9_wheel \
	stage15_g9_1e19_engine \
	stage18_hardened_1e19_engine \
	audit_composite_kills \
	stage21_g10_1e20_engine \
	stage22_additive_crossover \
	stage23_g10_doublecheck_engine \
	stage26_kneser_stabilizer \
	stage27_dahan_search_depth \
	stage28_bradford_1e9

.PHONY: all stage18-trapv clean

all: $(patsubst %,$(BINDIR)/%$(EXE),$(TARGETS))

$(BINDIR)/%$(EXE): %.c es_compat.h
	@$(MKDIR_P)
	$(CC) $(CFLAGS) $< -o $@ $(LDFLAGS)

stage18-trapv: stage18_hardened_1e19_engine.c es_compat.h
	@$(MKDIR_P)
	$(CC) -O3 -ftrapv -Wall -Wextra -Werror -pthread $< -o $(BINDIR)/stage18_hardened_1e19_engine_trapv$(EXE) $(LDFLAGS)

clean:
	$(RM_RF) $(patsubst %,$(BINDIR)/%$(EXE),$(TARGETS)) $(BINDIR)/stage18_hardened_1e19_engine_trapv$(EXE)
