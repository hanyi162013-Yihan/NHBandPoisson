module

public import NHBandPoisson.SchurFlagConeAction
public import NHBandPoisson.HermitianConeOpenPath
public import NHBandPoisson.OpenDiagonalSchurMoment

/-! The total Gram integral separates exactly from the anchored cone field. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexOrder BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem complexWishartConeWeight_mul_comm (n : ℕ) (A B : M) :
    complexWishartConeWeight n (A*B) = complexWishartConeWeight n (B*A) := by
  simp only [complexWishartConeWeight,Matrix.det_mul,Matrix.trace_mul_comm A B,mul_comm A.det B.det]

theorem complexWishartConeWeight_congruence_cycle {T : M} (hT : T.PosDef) (n : ℕ) (A : M) :
    complexWishartConeWeight n (T*A*Tᴴ) = complexWishartConeWeight n ((T*T)*A) := by
  have hTr : (T*A*Tᴴ).trace = ((T*T)*A).trace := by
    rw [Matrix.trace_mul_cycle,hT.isHermitian]
  have hDet : (T*A*Tᴴ).det = ((T*T)*A).det := by
    rw [hT.isHermitian]
    simp only [Matrix.det_mul]
    ring
  simp only [complexWishartConeWeight,hTr,hDet]

theorem lintegral_complexWishartConeWeight_mul_eq (n : ℕ) {S : M} (hS : S.PosDef) :
    (∫⁻ x, complexWishartConeWeight n (hermitianMatrixOfCoordinates x*S) ∂hermitianConeMeasure k) =
      ∫⁻ x, complexWishartConeWeight n (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k := by
  obtain ⟨T,hT,hTsq⟩ := exists_posDef_squareRoot hS
  let C := hermitianMatrixCongruence T
  let W (x : X) := complexWishartConeWeight n (hermitianMatrixOfCoordinates x)
  have hW : Measurable W := (measurable_complexWishartConeWeight k n).comp
    (continuous_hermitianMatrixOfCoordinates k).measurable
  have hC : Measurable C := C.toContinuousLinearMap.continuous.measurable
  have hEq (x : X) : complexWishartConeWeight n (hermitianMatrixOfCoordinates x*S) = W (C x) := by
    unfold W C
    rw [hermitianMatrixOfCoordinates_congruence,complexWishartConeWeight_congruence_cycle hT,hTsq,
      complexWishartConeWeight_mul_comm n S]
  simp_rw [hEq]
  rw [← lintegral_map hW hC,map_hermitianConeMeasure_congruence hT]

private theorem measurable_sum_cone_matrices {I Y : Type*} [Fintype I] [MeasurableSpace Y]
    (A : I → Y → M) (hA : ∀ i, Measurable (A i)) :
    Measurable (fun y ↦ ∑ i, A i y) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp_rw [Matrix.sum_apply]
  exact Finset.measurable_fun_sum _ (fun i _ ↦ (hA i).eval_matrix)

def anchoredConeField {n : ℕ} (ys : Fin n → X) : Fin (n+1) → M :=
  Fin.cons 1 (fun i ↦ hermitianMatrixOfCoordinates (ys i))

private theorem measurable_anchoredConeField (n : ℕ) :
    Measurable (anchoredConeField (k := k) (n := n)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact measurable_const
  · exact (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply j)

set_option maxHeartbeats 3600000 in
theorem lintegral_hermitianConeField_anchor (N n : ℕ) (G : (Fin (n+1) → M) → ℝ≥0∞)
    (hG : Measurable G)
    (hCong : ∀ (T : M), T.PosDef → ∀ (A : Fin (n+1) → M), (∀ i, (A i).PosDef) →
      G (fun i ↦ T*A i*Tᴴ)=G A) :
    (∫⁻ xs : Fin (n+1) → X,
      complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (xs i)) *
        G (fun i ↦ hermitianMatrixOfCoordinates (xs i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) =
      (∫⁻ x, complexWishartConeWeight N (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) *
        ∫⁻ ys : Fin n → X, G (anchoredConeField ys)
          ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k) := by
  let μ := hermitianConeMeasure k
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let R (xs : Fin (n+1) → X) (i : Fin (n+1)) := hermitianMatrixOfCoordinates (xs i)
  let B (ys : Fin n → X) := anchoredConeField ys
  let S (ys : Fin n → X) := ∑ i, B ys i
  let H (ys : Fin n → X) := G (B ys)
  let F (xs : Fin (n+1) → X) :=
    complexWishartConeWeight N (∑ i, R xs i) * G (R xs)
  let J (p : X × (Fin n → X)) :=
    complexWishartConeWeight N (hermitianMatrixOfCoordinates p.1 * S p.2) * H p.2
  have hR (i : Fin (n+1)) : Measurable (fun xs ↦ R xs i) :=
    (continuous_hermitianMatrixOfCoordinates k).measurable.comp (measurable_pi_apply i)
  have hB : Measurable B := measurable_anchoredConeField n
  have hS : Measurable S :=
    measurable_sum_cone_matrices (fun i ys ↦ B ys i) (fun i ↦ (measurable_pi_apply i).comp hB)
  have hH : Measurable H := hG.comp hB
  have hF : Measurable F :=
    ((measurable_complexWishartConeWeight k N).comp
      (measurable_sum_cone_matrices _ hR)).mul
      (hG.comp (measurable_pi_iff.mpr hR))
  have hJ : Measurable J :=
    ((measurable_complexWishartConeWeight k N).comp (measurable_matrixMul_complex
      ((continuous_hermitianMatrixOfCoordinates k).measurable.comp measurable_fst)
      (hS.comp measurable_snd))).mul (hH.comp measurable_snd)
  have hBpos (ys : Fin n → X) (hy : ∀ i, (hermitianMatrixOfCoordinates (ys i)).PosDef)
      (i : Fin (n+1)) : (B ys i).PosDef := Fin.cases Matrix.PosDef.one (fun j ↦ hy j) i
  have hFixed (x : X) (hx : (hermitianMatrixOfCoordinates x).PosDef) :
      (∫⁻ ys, F (Fin.cons x ys) ∂ν) = ∫⁻ ys, J (x,ys) ∂ν := by
    obtain ⟨T,hT,hTsq⟩ := exists_posDef_squareRoot hx
    let C := hermitianMatrixCongruence T
    let Q (ys : Fin n → X) := fun i ↦ C (ys i)
    have hC : MeasurePreserving C μ μ :=
      ⟨C.toContinuousLinearMap.continuous.measurable,map_hermitianConeMeasure_congruence hT⟩
    have hQ : MeasurePreserving Q ν ν := measurePreserving_pi _ _ (fun _ ↦ hC)
    let cons (ys : Fin n → X) : Fin (n+1) → X := Fin.cons x ys
    have hCons : Measurable cons := by
      apply measurable_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact measurable_const
      · exact measurable_pi_apply j
    let f (ys : Fin n → X) := F (cons ys)
    have hf : Measurable f := hF.comp hCons
    change (∫⁻ ys, f ys ∂ν) = _
    rw [← hQ.lintegral_comp hf]
    apply lintegral_congr_ae
    filter_upwards [ae_hermitianConeMeasure_pi_posDef n k] with ys hy
    have hFields : R (Fin.cons x (Q ys)) = fun i ↦ T*B ys i*Tᴴ := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change hermitianMatrixOfCoordinates x = T*1*Tᴴ
        rw [Matrix.mul_one,hT.isHermitian,hTsq]
      · change hermitianMatrixOfCoordinates (C (ys j)) = T*hermitianMatrixOfCoordinates (ys j)*Tᴴ
        exact hermitianMatrixOfCoordinates_congruence T (ys j)
    unfold f F
    rw [hFields,hCong T hT _ (hBpos ys hy),
      ← Finset.sum_mul,← Finset.mul_sum,complexWishartConeWeight_congruence_cycle hT,hTsq]
  have hFront :
      (∫⁻ xs, F xs ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) =
        ∫⁻ ys, ∫⁻ x, J (x,ys) ∂μ ∂ν := by
    rw [lintegral_pi_fin_cons μ n hF,lintegral_congr_ae ((ae_hermitianConeMeasure_posDef k).mono hFixed)]
    rw [← lintegral_prod _ hJ.aemeasurable,lintegral_prod_symm _ hJ.aemeasurable]
  have hBack (ys : Fin n → X) (hy : ∀ i, (hermitianMatrixOfCoordinates (ys i)).PosDef) :
      (∫⁻ x, J (x,ys) ∂μ) =
        (∫⁻ x, complexWishartConeWeight N (hermitianMatrixOfCoordinates x) ∂μ) * H ys := by
    have hPD : (S ys).PosDef := by
      unfold S
      rw [Fin.sum_univ_succ]
      change ((1:M) + ∑ i, hermitianMatrixOfCoordinates (ys i)).PosDef
      exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum _ (fun i _ ↦ (hy i).posSemidef))
    have hFactor : Measurable (fun x : X ↦ complexWishartConeWeight N
        (hermitianMatrixOfCoordinates x*S ys)) :=
      (measurable_complexWishartConeWeight k N).comp
        (measurable_matrixMul_complex (continuous_hermitianMatrixOfCoordinates k).measurable measurable_const)
    change (∫⁻ x, complexWishartConeWeight N (hermitianMatrixOfCoordinates x*S ys) * H ys ∂μ) = _
    rw [lintegral_mul_const _ hFactor,lintegral_complexWishartConeWeight_mul_eq N hPD]
  change (∫⁻ xs, F xs ∂Measure.pi (fun _ : Fin (n+1) ↦ μ)) = _
  rw [hFront,lintegral_congr_ae ((ae_hermitianConeMeasure_pi_posDef n k).mono hBack)]
  exact lintegral_const_mul _ hH

theorem lintegral_schurFlagConeAction_anchor (W N n : ℕ) :
    (∫⁻ xs : Fin (n+1) → X,
      complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (xs i)) *
        schurFlagConeActionWeight W (fun i ↦ hermitianMatrixOfCoordinates (xs i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) =
      (∫⁻ x, complexWishartConeWeight N (hermitianMatrixOfCoordinates x) ∂hermitianConeMeasure k) *
        ∫⁻ ys : Fin n → X, schurFlagConeActionWeight W (anchoredConeField ys)
          ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k) :=
  lintegral_hermitianConeField_anchor N n (schurFlagConeActionWeight W)
    (measurable_schurFlagConeActionWeight W)
    (fun _ hT A hA ↦ schurFlagConeActionWeight_congruence hT W A hA)

theorem lintegral_schurFlagConeAction_anchor_ne_top (W w N n : ℕ)
    (hw : 6*w ≤ W) (hkw : k ≤ 2*w)
    (hSize : Module.finrank ℝ X < w+k) (hN : k ≤ N) :
    (∫⁻ xs : Fin (n+1) → X,
      complexWishartConeWeight N (∑ i, hermitianMatrixOfCoordinates (xs i)) *
        schurFlagConeActionWeight W (fun i ↦ hermitianMatrixOfCoordinates (xs i))
        ∂Measure.pi (fun _ : Fin (n+1) ↦ hermitianConeMeasure k)) ≠ ⊤ := by
  rw [lintegral_schurFlagConeAction_anchor]
  apply ENNReal.mul_ne_top (lintegral_complexWishartConeWeight_ne_top hN)
  have hOpen : (∫⁻ ys : Fin n → X, hermitianConeOpenPathWeight w (1:M) ys
      ∂Measure.pi (fun _ : Fin n ↦ hermitianConeMeasure k)) ≠ ⊤ := by
    rw [lintegral_hermitianConeOpenPathWeight w n Matrix.PosDef.one]
    exact ENNReal.pow_ne_top (lintegral_hermitianConePairWeight_one_ne_top hkw hSize)
  apply ne_top_of_le_ne_top hOpen
  apply lintegral_mono_ae
  filter_upwards [ae_hermitianConeMeasure_pi_posDef n k] with ys hy
  exact exp_neg_mul_frameMassAction_anchor_le_openPath W w n Matrix.PosDef.one ys hy hw

end NHBandPoisson
