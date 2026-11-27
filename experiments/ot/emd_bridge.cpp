#include "vendor/pot/EMD.h"
#include <new>

extern "C" int gwipg_pot_emd(
    int n, int m, const double* a, const double* b, const double* costs,
    double* plan, double* alpha, double* beta, double* value,
    uint64_t max_iterations
) {
    try {
        // POT's legacy signature takes mutable pointers for these read-only inputs.
        return EMD_wrap(
            n, m, const_cast<double*>(a), const_cast<double*>(b),
            const_cast<double*>(costs), plan, alpha, beta, value,
            max_iterations, nullptr, nullptr
        );
    } catch (const std::bad_alloc&) {
        return -1;
    }
}
