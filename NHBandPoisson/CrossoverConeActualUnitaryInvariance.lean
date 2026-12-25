module

public import NHBandPoisson.CrossoverConeActualIsotropicCoupling

/-! The isotropic Gaussian mesh converges to the free cone law at every
positive time. Its finite-mesh unitary invariance therefore passes to the
free cone law, reducing the heat-law comparison to the radial marginal. -/

public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Unitary
open scoped Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "X[" k "]" => Fin k → ℝ

theorem tendsto_crossoverConeIsotropicMeshGramLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    Tendsto (crossoverConeIsotropicMeshGramLaw hT k) atTop
      (𝓝 (crossoverFreeWeylConeTerminalLaw hT k)) := by
  obtain ⟨r,hr,ν,δ,C,_,hLeft,hRight,hMom,hSmall⟩ :=
    exists_crossoverConeActualIsotropicFactorCoupling k
  let s (n : ℕ) : ℝ := T/(n+1:ℕ)
  have hN (n : ℕ) : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hs (n : ℕ) : 0 < s n := div_pos hT (hN n)
  have hStep : Tendsto s atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ?_
      (Eventually.of_forall fun n ↦ hs n)
    simpa only [s,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  refine tendsto_crossoverConeIsotropicMeshGramLaw_of_factor_coupling hT hr k
    (fun n ↦ ν (s n)) (fun n ↦ C*s n) (fun n ↦ δ (s n))
    (fun n ↦ hLeft (hs n)) (fun n ↦ hRight (hs n)) (hStep.eventually hMom)
    (B := C*T) ?_ ?_
  · apply Eventually.of_forall
    intro n
    apply le_of_eq
    unfold s
    field_simp [(hN n).ne']
  · have h := (hSmall.comp hStep).const_mul T
    simp only [mul_zero] at h
    refine h.congr fun n ↦ ?_
    change T*(δ (s n)/s n) = ((n+1:ℕ):ℝ)*δ (s n)
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm T (δ (s n)),mul_assoc,← div_eq_mul_inv]
    have hS : T/s n = ((n+1:ℕ):ℝ) := by
      unfold s
      field_simp [hT.ne',(hN n).ne']
    rw [hS,mul_comm]

theorem map_crossoverFreeWeylConeTerminalLaw_unitary {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : U[k+1]) :
    (crossoverFreeWeylConeTerminalLaw hT k : Measure M[k+1]).map
      (crossoverConeFactorCongruence u.val) = crossoverFreeWeylConeTerminalLaw hT k :=
  map_crossoverFreeWeylConeTerminalLaw_unitary_of_isotropic_mesh_limit hT k
    (tendsto_crossoverConeIsotropicMeshGramLaw hT k) u

theorem crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw_of_chamber
    {T : ℝ} (hT : 0<T) (k : ℕ)
    (hChamber : crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : X[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure (CrossoverWeylChamber (k+1)))) :
    crossoverFreeWeylConeTerminalLaw hT k = crossoverConeIdentityHeatOrbitalLaw (k+1) hT :=
  crossoverFreeWeylConeTerminalLaw_eq_identityHeatOrbitalLaw_of_chamber_and_unitary hT k hChamber
    (map_crossoverFreeWeylConeTerminalLaw_unitary hT k)

theorem crossoverWeightedCholeskyState_mass_one_of_chamber {T : ℝ} (hT : 0<T) (k : ℕ)
    (hChamber : crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : X[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure (CrossoverWeylChamber (k+1)))) :
    crossoverWeightedCholeskyState hT k univ = 1 :=
  crossoverWeightedCholeskyState_mass_one_of_identity_chamber_and_unitary hT k hChamber
    (map_crossoverFreeWeylConeTerminalLaw_unitary hT k)

end NHBandPoisson
