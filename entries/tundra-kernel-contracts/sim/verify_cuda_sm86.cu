// SPDX-License-Identifier: MIT
#include "matrix.hpp"
using namespace audit;

#ifdef PTX_SIM
// Exercise the runner and its two oracles on a host without CUDA.
// No emulated event timings or CUDA API results are reported.
struct DeviceBuffer {
    std::vector<float> storage;
    float* ptr;
    explicit DeviceBuffer(size_t n) : storage(n,poison), ptr(storage.data()) {}
    DeviceBuffer(const DeviceBuffer&) = delete;
};
static void upload(float* d,const float* h,size_t n) { std::copy_n(h,n,d); }
static void download(float* h,const float* d,size_t n) { std::copy_n(d,n,h); }
static void clear_out(float* d,size_t n) { std::fill_n(d,n,poison); }
#else
static void check(cudaError_t result) {
    if (result != cudaSuccess) throw std::runtime_error(cudaGetErrorString(result));
}
struct DeviceBuffer {
    float* ptr = nullptr;
    explicit DeviceBuffer(size_t n) { check(cudaMalloc(reinterpret_cast<void**>(&ptr), n*sizeof(float))); }
    ~DeviceBuffer() { cudaFree(ptr); }
    DeviceBuffer(const DeviceBuffer&) = delete;
};
struct Event {
    cudaEvent_t ev{};
    Event() { check(cudaEventCreate(&ev)); }
    ~Event() { cudaEventDestroy(ev); }
    Event(const Event&) = delete;
};

static void upload(float* d,const float* h,size_t n) {
    check(cudaMemcpy(d,h,n*sizeof(float),cudaMemcpyHostToDevice));
}
static void download(float* h,const float* d,size_t n) {
    check(cudaMemcpy(h,d,n*sizeof(float),cudaMemcpyDeviceToHost));
}
static void clear_out(float* d,size_t n) { check(cudaMemset(d,0xff,n*sizeof(float))); }
#endif

int main() try {
#ifdef PTX_SIM
    Runtime stream;
    std::puts("Runner self-test on ptx-sim (no GPU timing)");
#else
    cudaDeviceProp prop{};
    check(cudaGetDeviceProperties(&prop,0));
    std::printf("GPU %s sm_%d%d, times in microseconds per sliced batch (CUDA events)\n",
                prop.name,prop.major,prop.minor);
    Runtime stream = nullptr;
    Event start,stop;
    constexpr int repeats = 20;
    std::puts("cols pattern T tiles mean_us");
#endif
    Histogram solo_hist, host_hist;
    int cases = 0, rows = 0, errors = 0;
    for (int cols : widths) for (auto pat : patterns) {
        const auto x = inputs(cols,pat);
        const int tiles = chunks(cols);
        std::vector<float> solo(max_rows*tiles,poison), out(solo);
        DeviceBuffer dx(x.size()), ds(solo.size()), dy(out.size());
        upload(dx.ptr,x.data(),x.size());
        clear_out(ds.ptr,solo.size());
        for (int r = 0; r < max_rows; ++r)
            launch_rmsnorm_hc_sliced(stream,dx.ptr+r*cols,ds.ptr+r*tiles,1,cols);
        download(solo.data(),ds.ptr,solo.size());
        for (int n = 1; n <= max_rows; ++n) {
            ++cases;
            rows += n;
            clear_out(dy.ptr,n*tiles);
            launch_rmsnorm_hc_sliced(stream,dx.ptr,dy.ptr,n,cols);
            download(out.data(),dy.ptr,n*tiles);
            for (int i = 0; i < n*tiles; ++i) {
                const float ref = host_order(x.data()+i/tiles*cols,cols,i%tiles);
                solo_hist.add(out[i],solo[i]);
                host_hist.add(out[i],ref);
                if (!std::isfinite(out[i]) || f32_bits(out[i]) != f32_bits(solo[i]) ||
                    f32_bits(out[i]) != f32_bits(ref)) {
                    if (++errors <= 10) std::fprintf(stderr,
                        "T=%d cols=%d %s row=%d tile=%d bits=%08x solo=%08x host=%08x\n",
                        n,cols,pattern_name(pat),i/tiles,i%tiles,f32_bits(out[i]),f32_bits(solo[i]),f32_bits(ref));
                }
            }
#ifndef PTX_SIM
            check(cudaEventRecord(start.ev,stream));
            for (int j = 0; j < repeats; ++j) launch_rmsnorm_hc_sliced(stream,dx.ptr,dy.ptr,n,cols);
            check(cudaEventRecord(stop.ev,stream));
            check(cudaEventSynchronize(stop.ev));
            float ms = 0;
            check(cudaEventElapsedTime(&ms,start.ev,stop.ev));
            std::printf("%d %s %d %d %.3f\n",cols,pattern_name(pat),n,tiles,1000.f*ms/repeats);
#endif
        }
    }
    solo_hist.print("batch/solo");
    host_hist.print("batch/host");
    std::printf("cases=%d rows=%d mismatches=%d\n",cases,rows,errors);
    return errors || !solo_hist.clean() || !host_hist.clean();
} catch (const std::exception& e) { std::fprintf(stderr,"CUDA failure: %s\n",e.what()); return 1; }
