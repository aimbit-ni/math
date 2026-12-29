CXX ?= c++
CXXFLAGS := -O3 -std=c++17 -Wall -Wextra
NVCC ?= nvcc
ARCH ?= sm_80

# Point PTX_SIM_DIR to aimbit-ni/ptx-sim/include (contains ptx_sim/ptx_sim.hpp)
# and MULTIFLOAT_SRC to Zenodo 25727245 src/mf for full simulator cross-checks.
PTX_SIM_DIR ?= ../../../../ptx-sim/include
MULTIFLOAT_SRC ?= ../../../../multifloat/src/mf

.PHONY: all test nvcc-sm80 clean

all: test_sm80_mma_sim

test_sm80_mma_sim: test_sm80_mma_sim.cpp bsmf_sm80_mma.cuh mf16_fixed.hpp
	$(CXX) $(CXXFLAGS) -DPTX_SIM -I$(PTX_SIM_DIR) -I$(PTX_SIM_DIR)/ptx_sim -I$(MULTIFLOAT_SRC)/tests $< -o $@

test: test_sm80_mma_sim
	./test_sm80_mma_sim

nvcc-sm80:
	$(NVCC) -std=c++17 -O3 -arch=$(ARCH) -c sm80_inst.cu -o sm80_inst.o

clean:
	rm -f test_ptx_sim test_sm80_mma_sim sm80_inst.o
