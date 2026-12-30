# SPDX-License-Identifier: MIT
CXX = c++
CXXFLAGS := -std=c++17 -O2 -Wall -Wextra -Werror
SOURCES := audit.cpp ranking.cpp pipeline.cpp policy.cpp

.PHONY: all test clean
all: audit

audit: $(SOURCES) hooks.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $(SOURCES) -o $@

test: audit
	./audit

clean:
	rm -f audit
