#include "transport.h"
#include <highs/interfaces/highs_c_api.h>
#include <memory>

static LpStatus solve(const Transport& input, double* plan, int milliseconds) {
    const std::unique_ptr<void, decltype(&Highs_destroy)> model(Highs_create(), Highs_destroy);
    auto* handle = model.get();
    if (Highs_setBoolOptionValue(handle, "output_flag", 0) != kHighsStatusOk ||
        Highs_setIntOptionValue(handle, "threads", 1) != kHighsStatusOk ||
        Highs_setStringOptionValue(handle, "solver", "simplex") != kHighsStatusOk ||
        Highs_setDoubleOptionValue(handle, "primal_feasibility_tolerance", 1e-10) != kHighsStatusOk ||
        Highs_setDoubleOptionValue(handle, "time_limit", milliseconds / 1000.0) != kHighsStatusOk)
        return failed;

    const TransportCsc<HighsInt> matrix(input);
    const std::vector<double> lower(input.cells(), 0);
    const std::vector<double> upper(input.cells(), Highs_getInfinity(handle));
    if (Highs_passLp(
            handle, input.cells(), input.constraints(), input.cells() * 2,
            kHighsMatrixFormatColwise, kHighsObjSenseMinimize, 0,
            input.costs, lower.data(), upper.data(), matrix.rhs.data(),
            matrix.rhs.data(), matrix.starts.data(), matrix.indices.data(),
            matrix.coefficients.data()
        ) == kHighsStatusError || Highs_run(handle) == kHighsStatusError)
        return failed;

    const auto status = Highs_getModelStatus(handle);
    if (status == kHighsModelStatusTimeLimit) return time_limit;
    if (status != kHighsModelStatusOptimal) return failed;
    return Highs_getSolution(handle, plan, nullptr, nullptr, nullptr) == kHighsStatusOk
        ? optimal : failed;
}
