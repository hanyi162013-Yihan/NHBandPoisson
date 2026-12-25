module

public import NHBandPoisson.CrossoverArcBridgeResponseSummability

/-! The integrated norm bound permits commuting the winding sum and the
transfer expansion under the two bridge laws. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem crossoverArc_tsum_integral_tsum_comm {Ω I J : Type*} [MeasurableSpace Ω]
    [Countable I] [Countable J] {μ : Measure Ω} (F : I→J→Ω→ℂ)
    (hI : ∀ i j, Integrable (F i j) μ)
    (hAbs : Summable (fun p : I×J ↦ ∫ ω,‖F p.1 p.2 ω‖ ∂μ)) :
    (∑' j,∫ ω, (∑' i,F i j ω) ∂μ) = ∑' i,∑' j,∫ ω,F i j ω ∂μ := by
  let G (i : I) (j : J) := ∫ ω,F i j ω ∂μ
  have hF : Summable (Function.uncurry G) :=
    hAbs.of_norm_bounded (fun p ↦ norm_integral_le_integral_norm (F p.1 p.2))
  have hComm : (∑' i : I,∑' j : J,G i j) = ∑' j : J,∑' i : I,G i j :=
    hF.tsum_comm.symm
  calc
    _ = ∑' j : J,∑' i : I,G i j := by
      apply tsum_congr
      intro j
      have hInj : Function.Injective (fun i : I ↦ (i,j)) :=
        fun _ _ e ↦ congrArg (Prod.fst : I×J→I) e
      have h : Summable (fun i : I ↦ ∫ ω,‖F i j ω‖ ∂μ) := hAbs.comp_injective hInj
      exact (integral_tsum_of_summable_integral_norm (fun i ↦ hI i j) h).symm
    _ = _ := hComm.symm

local notation "P" => C(unitInterval,ℝ)

def crossoverArcWeightedBridgePair (T d : ℝ) (z : ℂ) (n : ℕ) (m : ℤ) (f : P×P) : ℂ :=
  z^n*(crossoverArcWeightedBridgeWord T d n m false f+crossoverArcWeightedBridgeWord T d n m true f)

theorem integrable_crossoverArcWeightedBridgePair {T : ℝ} (hT : 0≤T)
    (d : ℝ) (z : ℂ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    Integrable (crossoverArcWeightedBridgePair T d z n m) μ :=
  (((integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT d n m false).1).add
    (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT d n m true).1).const_mul _

theorem summable_integral_norm_crossoverArcWeightedBridgePair {T : ℝ} (hT : 0<T)
    (d : ℝ) (z : ℂ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    Summable (fun p : ℕ×ℤ ↦ ∫ f,‖crossoverArcWeightedBridgePair T d z p.1 p.2 f‖ ∂μ) := by
  intro μ
  have hA := summable_integral_norm_crossoverArcWeightedBridgeWord hT (norm_nonneg z) d false
  have hB := summable_integral_norm_crossoverArcWeightedBridgeWord hT (norm_nonneg z) d true
  refine (hA.add hB).of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) ?_
  rintro ⟨n,m⟩
  let X := crossoverArcWeightedBridgeWord T d n m false
  let Y := crossoverArcWeightedBridgeWord T d n m true
  have hX : Integrable X μ := (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT.le d n m false).1
  have hY : Integrable Y μ := (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT.le d n m true).1
  change (∫ f,‖z^n*(X f+Y f)‖ ∂μ)≤‖z‖^n*(∫ f,‖X f‖ ∂μ)+‖z‖^n*(∫ f,‖Y f‖ ∂μ)
  simp only [norm_mul,norm_pow,integral_const_mul,← mul_add,← integral_add hX.norm hY.norm]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hX.add hY).norm (hX.norm.add hY.norm) ?_)
    (pow_nonneg (norm_nonneg z) _)
  exact .of_forall fun f ↦ norm_add_le (X f) (Y f)

end NHBandPoisson
