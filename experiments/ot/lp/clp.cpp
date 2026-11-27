#include "transport.h"
#if __has_include(<coin/Clp_C_Interface.h>)
#include <coin/Clp_C_Interface.h>
#else
#include <Clp_C_Interface.h>
#endif
#include <algorithm>
#include <memory>

static LpStatus solve(const Transport& input, double* plan, int milliseconds) {
    const std::unique_ptr<Clp_Simplex, decltype(&Clp_deleteModel)>
        model(Clp_newModel(), Clp_deleteModel);
    const TransportCsc<CoinBigIndex> matrix(input);
    const std::vector<int> rows(matrix.indices.begin(), matrix.indices.end());
    Clp_setLogLevel(model.get(), 0);
    Clp_loadProblem(
        model.get(), input.cells(), input.constraints(), matrix.starts.data(),
        rows.data(), matrix.coefficients.data(), nullptr, nullptr,
        input.costs, matrix.rhs.data(), matrix.rhs.data()
    );
    Clp_setMaximumSeconds(model.get(), milliseconds / 1000.0);
    Clp_initialSolve(model.get());
    if (!Clp_isProvenOptimal(model.get()))
        return Clp_hitMaximumIterations(model.get()) ? time_limit : failed;
    std::copy_n(Clp_getColSolution(model.get()), input.cells(), plan);
    return optimal;
}
