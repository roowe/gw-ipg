#include "transport.h"
#include <glpk.h>
#include <memory>

static LpStatus solve(const Transport& input, double* plan, int milliseconds) {
    const std::unique_ptr<glp_prob, decltype(&glp_delete_prob)>
        model(glp_create_prob(), glp_delete_prob);
    auto* handle = model.get();
    glp_add_rows(handle, input.constraints());
    for (int row = 0; row < input.constraints(); ++row) {
        const double mass = input.demand(row);
        glp_set_row_bnds(handle, row + 1, GLP_FX, mass, mass);
    }
    glp_add_cols(handle, input.cells());
    const int entries = input.cells() * 2;
    std::vector<int> rows(entries + 1), cols(entries + 1);
    const std::vector<double> coefficients(entries + 1, 1);
    for (int cell = 0; cell < input.cells(); ++cell) {
        const int col = cell + 1;
        glp_set_col_bnds(handle, col, GLP_LO, 0, 0);
        glp_set_obj_coef(handle, col, input.costs[cell]);
        rows[2 * cell + 1] = cell / input.cols + 1;
        rows[2 * cell + 2] = input.rows + cell % input.cols + 1;
        cols[2 * cell + 1] = cols[2 * cell + 2] = col;
    }
    glp_load_matrix(handle, entries, rows.data(), cols.data(), coefficients.data());
    glp_smcp settings;
    glp_init_smcp(&settings);
    settings.msg_lev = GLP_MSG_OFF;
    settings.presolve = GLP_ON;
    settings.tm_lim = milliseconds;
    const auto result = glp_simplex(handle, &settings);
    if (result == GLP_ETMLIM) return time_limit;
    if (result != 0 || glp_get_status(handle) != GLP_OPT) return failed;
    for (int cell = 0; cell < input.cells(); ++cell)
        plan[cell] = glp_get_col_prim(handle, cell + 1);
    return optimal;
}
