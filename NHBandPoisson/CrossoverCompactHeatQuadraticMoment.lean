module

public import NHBandPoisson.CrossoverCompactHeatLogLikelihood
public import NHBandPoisson.GinibreSpectralHeatLogMoments
public import NHBandPoisson.GinibreAngularHeatRatioMeasurable

/-! The local quadratic heat correction has the required one-step
second moment for concentration under compact bridge conditioning. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators NNReal ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem measurable_crossoverCompactHeatQuadratic (k : ℕ) :
    Measurable (crossoverCompactHeatQuadratic (k:=k)) := by
  unfold crossoverCompactHeatQuadratic
  have hTrace : Continuous (fun X : M[k] ↦ X.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact ((measurable_ginibreHilbertSchmidtSq.const_mul _).sub (hTrace.measurable.pow_const 2)).div_const _

theorem crossoverCompactHeatQuadratic_nonneg {k : ℕ} (X : M[k]) (hX : X.IsHermitian) :
    0≤crossoverCompactHeatQuadratic X := by
  change _≤((k:ℝ)*ginibreHilbertSchmidtSq X-(X.trace.re)^2)/24
  rw [← crossoverCompactRootQuadratic_eq_hermitian k X hX]
  unfold crossoverCompactRootQuadratic
  positivity

theorem ginibreHilbertSchmidtSq_le_opNorm_sq {k : ℕ} (X : M[k]) :
    ginibreHilbertSchmidtSq X≤(k:ℝ)^2*‖X‖^2 := by
  rw [ginibreHilbertSchmidtSq_eq_sum]
  calc
    _ ≤ ∑ _i : Fin k,∑ _j : Fin k,‖X‖^2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreMatrixOperatorNorm X i j) 2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem crossoverCompactHeatQuadratic_le {k : ℕ} (X : M[k]) :
    crossoverCompactHeatQuadratic X≤((k:ℝ)^3/24)*‖X‖^2 := by
  have h := mul_le_mul_of_nonneg_left (ginibreHilbertSchmidtSq_le_opNorm_sq X) (Nat.cast_nonneg k)
  unfold crossoverCompactHeatQuadratic
  nlinarith only [h,sq_nonneg (X.trace.re)]

theorem integral_norm_pow_le_of_eLpNorm_le_ofReal
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X) [IsFiniteMeasure μ] {f : X→E}
    {p : ℕ} (hp : 0<p) {c : ℝ} (hc : 0≤c) (hf : MemLp f (p:ℝ≥0∞) μ)
    (h : eLpNorm f (p:ℝ≥0∞) μ≤ENNReal.ofReal c) :
    (∫ x,‖f x‖^p ∂μ)≤c^p := by
  have hi : Integrable (fun x ↦ ‖f x‖^p) μ := hf.integrable_norm_pow'
  have hPow : eLpNorm f (p:ℝ≥0∞) μ ^ p = (∫⁻ x,‖f x‖ₑ^p ∂μ) := by
    have he := eLpNorm_nnreal_pow_eq_lintegral (p:=(p:ℝ≥0)) (by exact_mod_cast hp.ne') hf.aestronglyMeasurable
    simpa only [ENNReal.coe_natCast,NNReal.coe_natCast,ENNReal.rpow_natCast] using he
  have hh : ENNReal.ofReal (∫ x,‖f x‖^p ∂μ)≤ENNReal.ofReal (c^p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity),ENNReal.ofReal_pow hc]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    rw [← hPow]
    exact pow_le_pow_left' h p
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hc _)).mp hh

theorem memLp_and_integral_sq_crossoverCompactHeatQuadratic_le
    {k : ℕ} {μ : Measure G[k]} [IsFiniteMeasure μ] {ζ : G[k]→M[k]} (hζ : Measurable ζ)
    (hX : ∀ u,(ζ u).IsHermitian) {c : ℝ} (hc : 0≤c)
    (hf : MemLp ζ 4 μ) (h : eLpNorm ζ 4 μ≤ENNReal.ofReal c) :
    let F := crossoverCompactHeatQuadratic ∘ ζ
    MemLp F 2 μ ∧ (∫ u,(F u)^2 ∂μ)≤((k:ℝ)^3/24)^2*c^4 := by
  intro F
  let D := (k:ℝ)^3/24
  have hD : 0≤D := by unfold D; positivity
  have hF : Measurable F := (measurable_crossoverCompactHeatQuadratic k).comp hζ
  have hDom (u : G[k]) : (F u)^2≤D^2*‖ζ u‖^4 := by
    calc
      _ ≤ (D*‖ζ u‖^2)^2 :=
        pow_le_pow_left₀ (crossoverCompactHeatQuadratic_nonneg _ (hX u)) (crossoverCompactHeatQuadratic_le _) 2
      _ = _ := by ring
  have hI : Integrable (fun u ↦ ‖ζ u‖^4) μ :=
    (show MemLp ζ ((4:ℕ):ℝ≥0∞) μ from hf).integrable_norm_pow'
  have hID : Integrable (fun u ↦ D^2*‖ζ u‖^4) μ := hI.const_mul _
  have hIF : Integrable (fun u ↦ (F u)^2) μ := by
    refine hID.mono' (hF.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hDom u
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hIF,(integral_mono hIF hID hDom).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by decide : 0<(4:ℕ)) hc hf h)
    (sq_nonneg D)

end NHBandPoisson
