#pragma once

#include <new>
#include <vector>

struct Transport {
    int rows;
    int cols;
    const double* a;
    const double* b;
    const double* costs;

    int cells() const { return rows * cols; }
    int constraints() const { return rows + cols; }
    double demand(int row) const { return row < rows ? a[row] : b[row - rows]; }
};

template<class Index>
struct TransportCsc {
    std::vector<Index> starts;
    std::vector<Index> indices;
    std::vector<double> coefficients;
    std::vector<double> rhs;

    explicit TransportCsc(const Transport& input)
        : starts(input.cells() + 1), indices(input.cells() * 2),
          coefficients(input.cells() * 2, 1), rhs(input.constraints()) {
        for (int k = 0; k < input.cells(); ++k) {
            starts[k] = 2 * k;
            indices[2 * k] = k / input.cols;
            indices[2 * k + 1] = input.rows + k % input.cols;
        }
        starts.back() = input.cells() * 2;
        for (int k = 0; k < input.constraints(); ++k) rhs[k] = input.demand(k);
    }
};

enum LpStatus { optimal, time_limit, failed, out_of_memory };

static LpStatus solve(const Transport& input, double* plan, int milliseconds);

extern "C" int gwipg_solve_lp(
    int rows, int cols, const double* a, const double* b, const double* costs,
    double* plan, int milliseconds
) {
    try {
        return solve({rows, cols, a, b, costs}, plan, milliseconds);
    } catch (const std::bad_alloc&) {
        return out_of_memory;
    }
}
