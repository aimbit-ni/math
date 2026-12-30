// SPDX-License-Identifier: MIT
// Declarations only for clang -fsyntax-only on hosts without the CUDA SDK.
// This directory is NEVER added to the nvcc include path.
#pragma once
#if !defined(__clang__) || !defined(__CUDA__) || !defined(AUDIT_SYNTAX_ONLY)
#error "syntax check only"
#endif
#define __device__ __attribute__((device))
#define __host__ __attribute__((host))
#define __global__ __attribute__((global))
#define __shared__ __attribute__((shared))
#define __forceinline__ inline __attribute__((always_inline))
#include <cstddef>
#include <cstdlib>
#include <cstring>
struct dim3 { unsigned x,y,z; constexpr dim3(unsigned a=1,unsigned b=1,unsigned c=1):x(a),y(b),z(c){} };
extern __device__ const dim3 threadIdx,blockIdx;
using cudaStream_t = struct Stream*;
using cudaEvent_t = struct EventHandle*;
struct cudaDeviceProp { char name[256]; int major,minor; };
enum cudaError_t { cudaSuccess };
enum cudaMemcpyKind { cudaMemcpyHostToDevice, cudaMemcpyDeviceToHost };
cudaError_t cudaConfigureCall(dim3,dim3,size_t=0,cudaStream_t=nullptr);
cudaError_t cudaGetDeviceProperties(cudaDeviceProp*,int);
cudaError_t cudaGetLastError();
const char* cudaGetErrorString(cudaError_t);
cudaError_t cudaFree(void*);
cudaError_t cudaMalloc(void**,size_t);
cudaError_t cudaMemset(void*,int,size_t);
cudaError_t cudaMemcpy(void*,const void*,size_t,cudaMemcpyKind);
cudaError_t cudaEventCreate(cudaEvent_t*);
cudaError_t cudaEventDestroy(cudaEvent_t);
cudaError_t cudaEventRecord(cudaEvent_t,cudaStream_t);
cudaError_t cudaEventSynchronize(cudaEvent_t);
cudaError_t cudaEventElapsedTime(float*,cudaEvent_t,cudaEvent_t);
__device__ void* memcpy(void*, const void*, size_t);
__device__ unsigned __ballot_sync(unsigned,int);
__device__ int __any_sync(unsigned,int);
__device__ int __all_sync(unsigned,int);
__device__ unsigned __shfl_sync(unsigned,unsigned,int,int);
__device__ unsigned __shfl_up_sync(unsigned,unsigned,unsigned,int);
__device__ unsigned __shfl_down_sync(unsigned,unsigned,unsigned,int);
__device__ unsigned __shfl_xor_sync(unsigned,unsigned,int,int);
__device__ size_t __cvta_generic_to_shared(const void*);
__device__ unsigned __funnelshift_l(unsigned,unsigned,unsigned);
__device__ unsigned __funnelshift_r(unsigned,unsigned,unsigned);
__device__ float __fmul_rn(float,float);
__device__ float __fmaf_rn(float,float,float);
