module

public import NHBandPoisson.GinibreConeSumCoordinates

/-! Congruence scales a fixed-sum slice by the single invariant density of its sum. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {k n : ℕ}
local notation "X" => HermitianMatrixCoordinates k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "V" => (Fin n → X)
local notation "F" => (Fin (n+1) → M)
local notation "S" => (Fin (n+1) → X)

def ginibreConeSimplexPartition (G : F → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y : V, ginibreConeTupleDensity G (ginibreConeSumSlice (hermitianMatrixReadout (1:M)) y)

theorem volume_map_ginibreConeCongruence {T : M} (hT : T.PosDef) :
    (volume : Measure V).map (fun y i ↦ hermitianMatrixCongruence T (y i)) =
      (ENNReal.ofReal ((T.det.re^(2*k))⁻¹))^n • volume := by
  let C := hermitianMatrixCongruence T
  let r := ENNReal.ofReal ((T.det.re^(2*k))⁻¹)
  let μ : Measure X := volume
  have hr : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMap : μ.map C = r • μ := volume_map_hermitianMatrixCongruence_posDef hT
  have hσ : SigmaFinite (r • μ) := by
    rw [← ENNReal.coe_toNNReal hr]
    exact inferInstanceAs (SigmaFinite (r.toNNReal • μ))
  let hMapSigma (_ : Fin n) : SigmaFinite (μ.map C) := by rw [hMap]; exact hσ
  let hS (_ : Fin n) : SigmaFinite (r • μ) := hσ
  let hBase (_ : Fin n) : SigmaFinite μ := inferInstanceAs (SigmaFinite (volume : Measure X))
  have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
  change (Measure.pi (fun _ : Fin n ↦ μ)).map (fun y i ↦ C (y i)) =
    r^n • Measure.pi (fun _ : Fin n ↦ μ)
  rw [Measure.pi_map_pi (f:=fun _ : Fin n ↦ C) (hμ:=hMapSigma) (fun _ ↦ hC.aemeasurable)]
  simp_rw [hMap]
  apply @Measure.pi_eq _ _ _ _ (fun _ : Fin n ↦ r • μ) hS
  intro R _
  have hScalar : (∏ _ : Fin n, r) = r^n := by simp
  rw [Measure.smul_apply,smul_eq_mul,@Measure.pi_pi _ _ _ _ (fun _ : Fin n ↦ μ) hBase R,
    ← hScalar,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.smul_apply r μ (R i)

theorem ginibreConeTupleDensity_congruence_of_eq_on_positive {G : F → ℝ≥0∞}
    {T : M} (hT : T.PosDef) (x : S)
    (hCong : (∀ i,(hermitianMatrixOfCoordinates (x i)).PosDef) →
      G (fun i ↦ T*hermitianMatrixOfCoordinates (x i)*Tᴴ)=
        G (fun i ↦ hermitianMatrixOfCoordinates (x i))) :
    ginibreConeTupleDensity G (fun i ↦ hermitianMatrixCongruence T (x i)) =
      (ENNReal.ofReal ((T.det.re^(2*k))⁻¹))^(n+1)*ginibreConeTupleDensity G x := by
  classical
  unfold ginibreConeTupleDensity
  simp only [hermitianConeWeight_congruence hT,hermitianMatrixOfCoordinates_congruence]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]
  by_cases hl : ∀ i, (hermitianMatrixOfCoordinates (x i)).PosDef
  · rw [hCong hl]
  · push Not at hl
    obtain ⟨i,hi⟩ := hl
    have hW : (∏ j, hermitianConeWeight (x j))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hermitianConeWeight,hi]
    simp [hW]

theorem ginibreConeTupleDensity_congruence {G : F → ℝ≥0∞}
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A)
    {T : M} (hT : T.PosDef) (x : S) :
    ginibreConeTupleDensity G (fun i ↦ hermitianMatrixCongruence T (x i)) =
      (ENNReal.ofReal ((T.det.re^(2*k))⁻¹))^(n+1)*ginibreConeTupleDensity G x :=
  ginibreConeTupleDensity_congruence_of_eq_on_positive hT x (hCong T hT _)

theorem lintegral_ginibreConeSimplex_at_sum_of_normalized_congruence
    (s : X) {G : F → ℝ≥0∞} (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      (∑ i,A i)=1 → G (fun i ↦ T*A i*Tᴴ)=G A) :
    (∫⁻ y : V, ginibreConeTupleDensity G (ginibreConeSumSlice s y)) =
      hermitianConeWeight s * ginibreConeSimplexPartition G := by
  classical
  let A := hermitianMatrixOfCoordinatesLinear k
  let u := hermitianMatrixReadout (1:M)
  let Z := ginibreConeSimplexPartition G
  by_cases hs : (A s).PosDef
  · obtain ⟨T,hT,hTsq⟩ := exists_posDef_squareRoot hs
    let C := hermitianMatrixCongruence T
    let Q (y : V) (i : Fin n) := C (y i)
    let f (y : V) := ginibreConeTupleDensity G (ginibreConeSumSlice s y)
    let r := ENNReal.ofReal ((T.det.re^(2*k))⁻¹)
    have hr : r≠0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr
      (pow_pos (Complex.pos_iff.mp hT.det_pos).1 _))).ne'
    have hr' : r≠⊤ := ENNReal.ofReal_ne_top
    have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
    have hQ : Measurable Q := measurable_pi_iff.mpr fun i ↦ hC.comp (measurable_pi_apply i)
    have hf : Measurable f := (measurable_ginibreConeTupleDensity hG).comp
      (measurable_ginibreConeSumSlice.comp (measurable_const.prodMk measurable_id))
    have hu : C u=s := by
      have h : hermitianMatrixOfCoordinates (C u)=hermitianMatrixOfCoordinates s := by
        rw [hermitianMatrixOfCoordinates_congruence,hermitianMatrixOfCoordinates_readout _ isHermitian_one,
          Matrix.mul_one,hT.isHermitian]
        exact hTsq
      simpa only [hermitianMatrixReadout_ofCoordinates] using congrArg hermitianMatrixReadout h
    have hSlice (y : V) : ginibreConeSumSlice s (Q y) = fun i ↦ C (ginibreConeSumSlice u y i) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change s - (∑ j, C (y j))=C (u-∑ j, y j)
        rw [map_sub,_root_.map_sum,hu]
      · rfl
    have hF (y : V) : f (Q y) = r^(n+1)*ginibreConeTupleDensity G (ginibreConeSumSlice u y) := by
      unfold f
      rw [hSlice,ginibreConeTupleDensity_congruence_of_eq_on_positive hT]
      intro hPos
      apply hCong T hT _ hPos
      change (∑ i,A (ginibreConeSumSlice u y i))=1
      rw [← _root_.map_sum A,sum_ginibreConeSumSlice]
      exact hermitianMatrixOfCoordinates_readout _ isHermitian_one
    have hW : hermitianConeWeight s = r := by
      have hD : (hermitianMatrixOfCoordinates s).det.re=T.det.re^2 := by
        have h := det_re_posDef_congruence hT (1:M)
        rw [Matrix.mul_one,hT.isHermitian,hTsq,Matrix.det_one,Complex.one_re,mul_one] at h
        exact h
      have hs' : (hermitianMatrixOfCoordinates s).PosDef := hs
      rw [hermitianConeWeight,ite_eq_left hs',hD,← pow_mul]
    have hInt : (∫⁻ y, f (Q y)) = r^n * ∫⁻ y, f y := by
      rw [← lintegral_map hf hQ,volume_map_ginibreConeCongruence hT,lintegral_smul_measure,smul_eq_mul]
    have hNew : (∫⁻ y, f (Q y)) = r^(n+1)*Z := by
      simp_rw [hF]
      exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top hr')
    change (∫⁻ y, f y)=hermitianConeWeight s*Z
    rw [hW]
    have hEq := hInt.symm.trans hNew
    rw [pow_succ,mul_assoc] at hEq
    have h := congrArg (fun z : ℝ≥0∞ ↦ (r^n)⁻¹*z) hEq
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel (pow_ne_zero _ hr) (ENNReal.pow_ne_top hr'),one_mul] using h
  · have hs' : ¬(hermitianMatrixOfCoordinates s).PosDef := hs
    rw [hermitianConeWeight,ite_eq_right hs',zero_mul]
    have hZero (y : V) : ginibreConeTupleDensity G (ginibreConeSumSlice s y)=0 := by
      let x := ginibreConeSumSlice s y
      have hb : ¬∀ i, (A (x i)).PosDef := by
        intro h
        have hS := Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ h i)
        rw [← _root_.map_sum A, sum_ginibreConeSumSlice] at hS
        exact hs hS
      push Not at hb
      obtain ⟨i,hi⟩ := hb
      unfold ginibreConeTupleDensity
      have hW : (∏ j, hermitianConeWeight (x j))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact ite_eq_right hi
      rw [hW,zero_mul]
    simp_rw [hZero,lintegral_zero]

theorem lintegral_ginibreConeSimplex_at_sum
    (s : X) {G : F → ℝ≥0∞} (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : F), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A) :
    (∫⁻ y : V, ginibreConeTupleDensity G (ginibreConeSumSlice s y)) =
      hermitianConeWeight s * ginibreConeSimplexPartition G :=
  lintegral_ginibreConeSimplex_at_sum_of_normalized_congruence s hG
    (fun T hT A hA _ ↦ hCong T hT A hA)

end NHBandPoisson
