# SPDX-License-Identifier: MIT
CXX = c++
CXXFLAGS := -std=c++17 -O2 -Wall -Wextra -Werror -pthread
CPPFLAGS := -Iinclude
SOURCES := verify_ptx_sim_audit.cpp
HEADERS := include/ptx_sim/ptx_sim.hpp include/ptx_sim/cuda_bridge.cuh

.PHONY: all test clean
all: verify_ptx_sim_audit

verify_ptx_sim_audit: $(SOURCES) $(HEADERS)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(SOURCES) -o $@

test: verify_ptx_sim_audit
	./verify_ptx_sim_audit

clean:
	rm -f verify_ptx_sim_audit
