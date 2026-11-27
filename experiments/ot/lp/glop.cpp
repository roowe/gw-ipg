#include "transport.h"
#include <ortools/linear_solver/linear_solver.h>
#include <absl/time/time.h>

static LpStatus solve(const Transport& input, double* plan, int milliseconds) {
    using operations_research::MPConstraint;
    using operations_research::MPSolver;
    MPSolver model("balanced_transport", MPSolver::GLOP_LINEAR_PROGRAMMING);
    model.SetTimeLimit(absl::Milliseconds(milliseconds));
    std::vector<MPConstraint*> rows(input.constraints());
    for (int row = 0; row < input.constraints(); ++row) {
        const double mass = input.demand(row);
        rows[row] = model.MakeRowConstraint(mass, mass);
    }
    auto* objective = model.MutableObjective();
    objective->SetMinimization();
    for (int cell = 0; cell < input.cells(); ++cell) {
        auto* variable = model.MakeNumVar(0, model.infinity(), "");
        rows[cell / input.cols]->SetCoefficient(variable, 1);
        rows[input.rows + cell % input.cols]->SetCoefficient(variable, 1);
        objective->SetCoefficient(variable, input.costs[cell]);
    }
    const auto status = model.Solve();
    if (status == MPSolver::FEASIBLE || status == MPSolver::NOT_SOLVED) return time_limit;
    if (status != MPSolver::OPTIMAL) return failed;
    for (int cell = 0; cell < input.cells(); ++cell)
        plan[cell] = model.variable(cell)->solution_value();
    return optimal;
}
