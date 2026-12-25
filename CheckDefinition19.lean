import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import ExpandedDefinition19

/-!
Run `lake env lean CheckDefinition19.lean` from the repository root
after `lake build`. This prints the two formulations, checks the proof
dependencies and audits the heat laws and the equality of the integrals.
-/

open Lean NHBandPoisson

#print definition19Correlation
#print crossoverBridgeIntegral
#print Definition19Solves
#check definition19Cone_generator
#check definition19Unitary_generator
#check definition19_integral
#check definition19_correspondence
#check expanded_definition1_9
#check expanded_theorem1_8a_bridge

set_option maxHeartbeats 2000000 in
run_cmd do
  let env ← getEnv
  let steps := [
    (``definition19Unitary_generator, [``definition19Unitary_generator_one]),
    (``definition19Unitary_generator_one, [``definition19_heat_chart, ``definition19_heat_gaussian]),
    (``expanded_theorem1_8a_bridge, [``expanded_theorem1_8, ``expanded_definition1_9]),
    (``expanded_definition1_9, [``definition19_correspondence, ``definition19_real]),
    (``definition19_correspondence, [``definition19_integral, ``definition19Phi_solves]),
    (``definition19_integral, [``definition19_integrand, ``definition19_fubini, ``definition19_volume,
      ``definition19Law_support, ``crossoverCenterCanonicalLimit_convergence]),
    (``definition19_integrand, [``definition19_determinant, ``definition19_source,
      ``definition19Frame_normalized, ``definition19Unitary_val, ``definition19Winding_sign])]
  for (name, deps) in steps do
    let some (.thmInfo t) := env.checked.get.find? name
      | throwError "Expected a theorem {name}"
    let used := t.value.getUsedConstantsAsSet
    for d in deps do
      unless used.contains d do
        throwError "The proof of {name} no longer uses {d}"
    logInfo m!"Verified direct proof dependencies of {name}."
  let names := [``continuous_definition19FramePath,
    ``definition19Unitary_generator,
    ``definition19Unitary_generator_one,
    ``definition19NormalTest_ray,
    ``definition19_heat_chart,
    ``definition19_heat_gaussian,
    ``definition19Velocity_skew,
    ``definition19Unitary_metric,
    ``definition19Unitary_span,
    ``definition19UnitaryRay_origin,
    ``definition19UnitaryRay_deriv,
    ``definition19UnitaryRay_normal,
    ``definition19ConeAxis_acceleration_sum,
    ``definition19ConeAxis_hermitian,
    ``definition19ConeAxis_metric,
    ``definition19ConeAxis_span,
    ``definition19Cone_generator,
    ``definition19Cone_koszul,
    ``definition19Cone_metric_derivative,
    ``definition19FramePath_eq_readout,
    ``definition19Frame_continuous,
    ``definition19Frame_integral,
    ``definition19Frame_law,
    ``definition19Frame_law_iff,
    ``definition19Frame_loop,
    ``definition19Frame_normalized,
    ``definition19Frame_posDef,
    ``definition19Law_support,
    ``definition19Phi_solves,
    ``definition19Unitary_continuous,
    ``definition19Unitary_endpoints,
    ``definition19Unitary_val,
    ``definition19Winding_lift,
    ``definition19Winding_sign,
    ``definition19_angular_mem,
    ``definition19_correspondence,
    ``definition19_determinant,
    ``definition19_fubini,
    ``definition19_heat_bridge,
    ``definition19_heat_character,
    ``definition19_heat_generator,
    ``definition19_heat_schedule,
    ``definition19_integral,
    ``definition19_integrand,
    ``definition19_loop_ae,
    ``definition19_normalized_determinant,
    ``definition19_positive_cost,
    ``definition19_prefactor,
    ``definition19_real,
    ``definition19_solution_exists,
    ``definition19_source,
    ``definition19_source_exponent,
    ``definition19_strict_entries,
    ``definition19_time,
    ``definition19_volume,
    ``definition19_winding_ae,
    ``expanded_definition1_9,
    ``expanded_theorem1_8a_bridge]
  for n in names do
    let some (.thmInfo _) := env.checked.get.find? n
      | throwError "Missing theorem {n}"
    let axs ← collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on unexpected axiom {a}"
    logInfo m!"{n} depends on axioms {axs.toList}"
  logInfo m!"Checked {names.length} theorems and {steps.length} dependency lists."
