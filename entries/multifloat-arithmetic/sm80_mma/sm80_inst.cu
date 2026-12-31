// SPDX-License-Identifier: Apache-2.0
#include "bsmf_sm80_mma.cuh"
namespace bsmf::sm80 {
#define INSTANTIATE(W,B) template void run_gemm<W,B,Args>(const Args&,size_t,cudaStream_t)
INSTANTIATE(4,8);
INSTANTIATE(4,16);
INSTANTIATE(4,32);
INSTANTIATE(6,8);
INSTANTIATE(6,16);
INSTANTIATE(6,32);
#undef INSTANTIATE
}
