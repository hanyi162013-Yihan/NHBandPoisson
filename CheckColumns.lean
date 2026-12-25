import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import NHBandPoisson.PoissonColumnArcDecay

/-! Run with `lake env lean CheckColumns.lean` to trace the two
all-length estimates (6.7) and the ring decay after (6.9).
Only dependencies inside this project are traversed. -/

open Lean NHBandPoisson

set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  for (root, col) in [(``poisson_arc_ring_decay, ``poisson_equation_6_8_all),
      (``poisson_equation_6_7_all, ``poisson_equation_6_8_all),
      (``poisson_equation_6_7_all_two_terms, ``poisson_equation_6_8_all_two_terms)] do
    logInfo m!"Checking {root}."
    let axs ← collectAxioms root
    for a in axs do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
        throwError "Unexpected axiom {a}"
    let mods := env.header.moduleNames
    let mut seen : NameSet := {}
    let mut todo := #[root]
    let mut checked : Nat := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some i := env.getModuleIdxFor? n then
        let m := mods[i.toNat]!
        if [`Mathlib, `Init, `Lean, `Std, `Batteries, `Qq, `Aesop].any (·.isPrefixOf m) then
          continue
      let some v := env.checked.get.find? n
        | throwError "Missing declaration {n}"
      checked := checked + 1
      for d in v.getUsedConstantsAsSet do
        if !seen.contains d then
          todo := todo.push d
    logInfo m!"Traversed {checked} declarations before reaching external library boundaries."
    let extra := if root == ``poisson_arc_ring_decay then [``poisson_equation_6_7_all,
        ``poisson_arc_pair, ``poisson_arc_actions_open, ``poisson_arc_actions_ring, ``poisson_arc_evaluate,
        ``poisson_equation_6_9, ``poisson_arc_absorb, ``poisson_arc_source_tail] else []
    for n in extra ++ [col, ``poisson_evaluation_of_end_columns, ``poisson_short_completed_column,
        ``poisson_short_mean_of_moment, ``poisson_completed_moment_width,
        ``poisson_short_transfer, ``DirectionSpectrum.short_comparison,
        ``PoissonShortDirection.detMass_integral, ``poisson_ordinary_moment_width,
        ``poisson_short_gibbs, ``poisson_short_dilation,
        ``poisson_equation_6_8_two_terms, ``poisson_column_fixed_transfer,
        ``poisson_sharp_transfer_window, ``poisson_ratio_sharp_mgf, ``poisson_marginal_log_shift,
        ``probe_marginal_line_tolerance, ``poisson_fixed_flat_score_tolerance] do
      unless seen.contains n do
        throwError "Missing step {n}"
      logInfo m!"Verified dependency on {n}"
    logInfo m!"Axioms of {root} are {axs.toList}."
