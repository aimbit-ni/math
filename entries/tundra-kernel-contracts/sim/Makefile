# SPDX-License-Identifier: MIT
CXX := clang++
CXXFLAGS := -O2 -std=c++17 -Wall -Wextra -Werror -ffp-contract=off -Iinclude
NVCC ?= nvcc
ARCH ?= sm_86
BRIDGE := tundra_butterfly_bridge.cuh matrix.hpp stress.hpp include/ptx_sim/cuda_bridge.cuh
.PHONY: test clean cuda-sm86 cuda-sm80 cuda-syntax

test: test_ptx_butterfly_sim test_cpu_contracts test_cuda_runner_host
	./test_ptx_butterfly_sim
	./test_cpu_contracts
	./test_cuda_runner_host

test_cuda_runner_host: verify_cuda_sm86.cu $(BRIDGE) include/ptx_sim/ptx_sim.hpp
	$(CXX) $(CXXFLAGS) -DPTX_SIM -x c++ $< -o $@

test_ptx_butterfly_sim: test_ptx_butterfly_sim.cpp $(BRIDGE) include/ptx_sim/ptx_sim.hpp
	$(CXX) $(CXXFLAGS) -DPTX_SIM $< -o $@

test_cpu_contracts: test_cpu_contracts.cpp include/tundra/plugins/gguf_module_manifest.cpp $(wildcard include/tundra/*.hpp include/tundra/*/*.hpp)
	$(CXX) $(CXXFLAGS) $(filter %.cpp,$^) -fsanitize=undefined -fno-sanitize-recover=undefined -o $@

cuda-sm80: ARCH=sm_80
cuda-sm86 cuda-sm80: verify_cuda_sm86.cu $(BRIDGE)
	$(NVCC) -O3 -std=c++17 -arch=$(ARCH) --fmad=false --ftz=false -Iinclude $< -o verify_cuda_sm86
	./verify_cuda_sm86

clean:
	rm -f test_ptx_butterfly_sim test_cpu_contracts test_cuda_runner_host verify_cuda_sm86

# No CUDA SDK, code generation or link required. Force-include before STL wrappers.
SYNTAX_FLAGS := -x cuda -std=c++17 -nocudainc -nocudalib --cuda-gpu-arch=sm_86 \
	-fsyntax-only -DAUDIT_SYNTAX_ONLY -Isyntax -Iinclude -include syntax/cuda_runtime.h
cuda-syntax:
	$(CXX) $(SYNTAX_FLAGS) --cuda-host-only verify_cuda_sm86.cu
	$(CXX) $(SYNTAX_FLAGS) --cuda-device-only verify_cuda_sm86.cu
