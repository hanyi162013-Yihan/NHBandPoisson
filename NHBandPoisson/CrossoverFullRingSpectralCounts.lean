module

public import NHBandPoisson.CrossoverFullRingShiftedTransport
public import NHBandPoisson.PoissonWindowCountVariation
public import NHBandPoisson.SchurFlagRingSpatialHaarCoarea
public import NHBandPoisson.CrossoverBandMixedFactorialCounts

/-! For the full ring, the shifted pencil counts agree almost surely
with the unfolded counts of the shifted band matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ}
local notation "I" => Site W L
local notation "M" => BandMatrix W L
local notation "B" => BandEigenvalueIndex W L

set_option maxHeartbeats 2500000 in
theorem crossoverFullRingWindowEquationCount_eq_scaledBandWindowCount_of_simple
    (X : M) (b : Fin L → ℂ) {ε : ℝ} (hε : ε ≠ 0) (D : Set ℂ) :
    let Y := X + Matrix.diagonal (fun i : I ↦ (ε : ℂ) * b i.1)
    Y.charpoly.Separable →
      crossoverArcWindowEquationCount Finset.univ X (-b) (ε : ℂ) D = scaledBandWindowCount ε⁻¹ 0 D Y := by
  classical
  intro Y hY
  let p := crossoverRingArcPencilPolynomial Finset.univ X (-b) (ε : ℂ)
  let f (j : B) := ((ε⁻¹ : ℝ) : ℂ) * orderedEigenvalues Y j
  let s := (Finset.univ : Finset B).filter fun j ↦ f j ∈ D
  have hεC : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have hinv : ((ε⁻¹ : ℝ) : ℂ) = (ε : ℂ)⁻¹ := Complex.ofReal_inv _
  have hInjective : Function.Injective f := by
    intro i j h
    change ((ε⁻¹ : ℝ) : ℂ) * orderedEigenvalues Y i = ((ε⁻¹ : ℝ) : ℂ) * orderedEigenvalues Y j at h
    rw [hinv] at h
    exact orderedEigenvalues_injective_of_separable hY (mul_left_cancel₀ (inv_ne_zero hεC) h)
  have hEval (u : ℂ) : p.eval u = (Y - ((ε : ℂ) * u) • (1 : M)).det := by
    unfold p
    rw [eval_crossoverRingArcPencilPolynomial]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, Finset.mem_univ, ite_true, Pi.neg_apply, smul_eq_mul, mul_one, Y]
      ring
    · simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, smul_zero, sub_zero, add_zero]
  have hRoot (u : ℂ) : p.eval u = 0 ↔ Y.charpoly.IsRoot ((ε : ℂ) * u) := by
    rw [hEval, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hNeg : Y - ((ε : ℂ) * u) • (1 : M) = -(((ε : ℂ) * u) • (1 : M) - Y) := (neg_sub _ _).symm
    rw [hNeg, Matrix.det_neg, mul_eq_zero]
    have hDiag : ((ε : ℂ) * u) • (1 : M) = Matrix.diagonal (fun _ : I ↦ (ε : ℂ) * u) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hDiag]
    simp
  have hSet : f '' (s : Set B) = {u | u ∈ D ∧ p.eval u = 0} := by
    ext u
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(Finset.mem_filter.mp hj).2, (hRoot _).mpr ?_⟩
      have hz : (ε : ℂ) * f j = orderedEigenvalues Y j := by
        unfold f
        rw [hinv, ← mul_assoc, mul_inv_cancel₀ hεC, one_mul]
      rw [hz]
      exact orderedEigenvalues_isRoot Y j
    · intro hu
      have hMem := (Polynomial.mem_roots Y.charpoly_monic.ne_zero).mpr ((hRoot u).mp hu.2)
      obtain ⟨j, hj⟩ := (mem_roots_iff_exists_orderedEigenvalues Y ((ε : ℂ) * u)).mp hMem
      have hfu : f j = u := by
        unfold f
        rw [hinv, hj, ← mul_assoc, inv_mul_cancel₀ hεC, one_mul]
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu.symm ▸ hu.1⟩, hfu⟩
  change {u | u ∈ D ∧ p.eval u = 0}.encard.toNat = _
  rw [← hSet, hInjective.encard_image, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
  unfold scaledBandWindowCount finitePointWindowCount
  simp only [sub_zero, s, f]

theorem ae_matrixLaw_charpoly_separable_after_diagonal (hW : 0 < W) (δ : I → ℂ) :
    ∀ᵐ X ∂matrixLaw W L, (X + Matrix.diagonal δ).charpoly.Separable := by
  let D := {X : M | ¬ X.charpoly.Separable}
  let T (X : M) := X + Matrix.diagonal δ
  let F := D.indicator (1 : M → ℝ≥0∞)
  have hD : MeasurableSet D := measurableSet_charpoly_separable.compl
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  have hF : Measurable F := measurable_const.indicator hD
  have hInt := lintegral_matrixLaw_add_diagonal hW δ F hF
  have h0 : (∫⁻ X, crossoverArcOrdinaryPinLikelihood δ X * F X ∂matrixLaw W L) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_charpoly_separable hW] with X hX
    have hNot : X ∉ D := by simpa only [D, mem_ofPred_eq, not_not] using hX
    simp only [F, indicator_of_notMem hNot, mul_zero]
  have hEq : (∫⁻ X, F (T X) ∂matrixLaw W L) = matrixLaw W L (T ⁻¹' D) := by
    rw [← lintegral_indicator_one (hD.preimage hT)]
    apply lintegral_congr
    intro X
    by_cases h : T X ∈ D
    · rw [show F (T X) = 1 from indicator_of_mem h _]
      exact (indicator_of_mem (show X ∈ T ⁻¹' D from h) (1 : M → ℝ≥0∞)).symm
    · rw [show F (T X) = 0 from indicator_of_notMem h _]
      exact (indicator_of_notMem (show X ∉ T ⁻¹' D from h) (1 : M → ℝ≥0∞)).symm
  rw [ae_iff]
  change matrixLaw W L (T ⁻¹' D) = 0
  rw [← hEq]
  exact hInt.trans h0

set_option maxHeartbeats 2500000 in
theorem lintegral_crossoverFullRingShiftedCountLaw_eq_deterministicSpectralMixture
    {J K : Type*} [Fintype J] [Fintype K] (hW : 0 < W) (B₀ : J → Finset (Fin L))
    {ε : ℝ} (hε : ε ≠ 0) {r : ℝ} (hr : 0 < r) (D : K → Set ℂ) (hD : ∀ i, IsCompact (D i))
    (F : (K → ℕ) → ℝ≥0∞) :
    let ρ := Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift r)
    let T (t : J → ℂ) (X : M) := X + Matrix.diagonal (fun i : I ↦ (ε : ℂ) * crossoverArcShiftProfile B₀ t i.1)
    (∫⁻ v, F v ∂crossoverFullRingShiftedCountLaw (W := W) B₀ (ε : ℂ) r D) =
      ∫⁻ t, (∫⁻ v, F v ∂scaledBandWindowCountVectorLaw ((matrixLaw W L).map (T t)) ε⁻¹ 0 D) ∂ρ := by
  intro ρ T
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift r) := isProbabilityMeasure_crossoverArcUniformDiskShift hr
  let G (p : M × (J → ℂ)) (i : K) := crossoverArcWindowEquationCount Finset.univ p.1
    (fun b ↦ -crossoverArcShiftProfile B₀ p.2 b) (ε : ℂ) (D i)
  have hG : Measurable G := Measurable.of_eval fun i ↦ measurable_crossoverFullRingShiftedWindowCount B₀ _ (hD i)
  have hF : Measurable F := Measurable.of_discrete
  have hFG : Measurable (fun p : M × (J → ℂ) ↦ F (G p)) := hF.comp hG
  unfold crossoverFullRingShiftedCountLaw
  rw [lintegral_map hF hG, lintegral_prod_symm' _ hFG]
  apply lintegral_congr
  intro t
  let δ (i : I) := (ε : ℂ) * crossoverArcShiftProfile B₀ t i.1
  let H (X : M) (i : K) := scaledBandWindowCount ε⁻¹ 0 (D i) X
  have hH : Measurable H := measurable_scaledBandWindowCountVector _ _ (fun i ↦ (hD i).measurableSet)
  have hT : Measurable (T t) := (continuous_id.add continuous_const).measurable
  have hFH : Measurable (fun X : M ↦ F (H X)) := hF.comp hH
  unfold scaledBandWindowCountVectorLaw
  rw [lintegral_map hF hH, lintegral_map hFH hT]
  apply lintegral_congr_ae
  filter_upwards [ae_matrixLaw_charpoly_separable_after_diagonal hW δ] with X hX
  apply congrArg F
  funext i
  exact crossoverFullRingWindowEquationCount_eq_scaledBandWindowCount_of_simple X (crossoverArcShiftProfile B₀ t)
    hε (D i) hX

theorem lintegral_crossoverFullRingShiftedCountLaw_mixedFactorial_eq_spectralMixture
    {J K : Type*} [Fintype J] [Fintype K] (hW : 0 < W) (B₀ : J → Finset (Fin L))
    {ε : ℝ} (hε : ε ≠ 0) {r : ℝ} (hr : 0 < r) (D : K → Set ℂ) (hD : ∀ i, IsCompact (D i))
    (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (p : K → ℕ) :
    let ρ := Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift r)
    let T (t : J → ℂ) (X : M) := X + Matrix.diagonal (fun i : I ↦ (ε : ℂ) * crossoverArcShiftProfile B₀ t i.1)
    (∫⁻ v, ENNReal.ofReal (crossoverMixedCountFactorial p v)
      ∂crossoverFullRingShiftedCountLaw (W := W) B₀ (ε : ℂ) r D) =
      ∫⁻ t, bandSpectralFactorialIntensity ((matrixLaw W L).map (T t)) (∑ i, p i) ε⁻¹ 0
        (crossoverWindowFactorialTest p D) ∂ρ := by
  intro ρ T
  rw [lintegral_crossoverFullRingShiftedCountLaw_eq_deterministicSpectralMixture hW B₀ hε hr D hD]
  apply lintegral_congr
  intro t
  exact lintegral_scaledBandWindowCountVectorLaw_mixedFactorial ((matrixLaw W L).map (T t)) ε⁻¹ 0 p D
    (fun i ↦ (hD i).measurableSet) hDis

theorem isProbabilityMeasure_crossoverFullRingShiftedCountLaw
    {J K : Type*} [Fintype J] (B₀ : J → Finset (Fin L)) (ε : ℂ) {r : ℝ} (hr : 0 < r)
    (D : K → Set ℂ) (hD : ∀ i, IsCompact (D i)) :
    IsProbabilityMeasure (crossoverFullRingShiftedCountLaw (W := W) B₀ ε r D) := by
  have : IsProbabilityMeasure (crossoverArcUniformDiskShift r) := isProbabilityMeasure_crossoverArcUniformDiskShift hr
  unfold crossoverFullRingShiftedCountLaw
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  exact (Measurable.of_eval fun i ↦ measurable_crossoverFullRingShiftedWindowCount B₀ ε (hD i)).aemeasurable

end NHBandPoisson
