module

public import NHBandPoisson.GrowingDensityPinnedTableNormalization
public import NHBandPoisson.GrowingDensityPinConditionalGibbs

/-! Uniform coordinate regularity of the positive pinned table sums in
the distinguished and transverse branches. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators NNReal

namespace NHBandPoisson

variable {n W : ℕ}

/-- The pinned mass exponent is `log (μ_r / sqrt (μ_0*μ_n))` in
log-increment coordinates. -/
def growingDensityPinnedMassExponent (r : Fin (n+1)) (x : Fin n → ℝ) : ℝ :=
  (∑ i, if i.val < r.val then x i else -x i)/2

def growingDensityPinnedMassFactor (r : Fin (n+1)) (x : Fin n → ℝ) : ℝ :=
  Real.exp (growingDensityPinnedMassExponent r x)*openPathVertexRatio x r

theorem growingDensityPinnedMassFactor_pos (r : Fin (n+1)) (x : Fin n → ℝ) :
    0 < growingDensityPinnedMassFactor r x :=
  mul_pos (Real.exp_pos _) (openPathVertexRatio_pos _ _)

theorem growingDensityPinnedMassFactor_le (r : Fin (n+1)) (x y : Fin n → ℝ) :
    growingDensityPinnedMassFactor r x ≤
      Real.exp (2*∑ i, |x i-y i|)*growingDensityPinnedMassFactor r y := by
  let d := ∑ i, |x i-y i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hExp : growingDensityPinnedMassExponent r x ≤ growingDensityPinnedMassExponent r y+d := by
    unfold growingDensityPinnedMassExponent
    have h : (∑ i, (if i.val < r.val then x i else -x i)) -
        (∑ i, (if i.val < r.val then y i else -y i)) ≤ d := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        split
        · exact le_abs_self _
        · linarith only [neg_le_abs (x i-y i)]
    linarith only [h, hd]
  unfold growingDensityPinnedMassFactor
  calc
    _ ≤ Real.exp (growingDensityPinnedMassExponent r y+d)*(Real.exp d*openPathVertexRatio y r) :=
      mul_le_mul (Real.exp_le_exp.mpr hExp) (openPathVertexRatio_le x y r)
        (openPathVertexRatio_pos _ _).le (Real.exp_nonneg _)
    _ = _ := by rw [Real.exp_add, two_mul, Real.exp_add]; ring

private theorem growingDensityPinnedTableConstant_nonneg (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) {q : ℝ} (hq : 0 ≤ q) (x : KernelFullTable n) :
    0 ≤ growingDensityPinnedTableReferenceWeight W r q x *
        (growingDensityPinnedReferenceBranchFactor W r transverse (growingDensityPinnedTableCapacity W r x.1) *
          ∏ e, growingDensityPinnedFixedSignMarkFactor W r κ x e) := by
  have hRef : 0 ≤ growingDensityPinnedTableReferenceWeight W r q x := by
    unfold growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
    exact Finset.prod_nonneg fun i _ ↦
      mul_nonneg (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)
  refine mul_nonneg hRef (mul_nonneg ?_ (Finset.prod_nonneg fun e _ ↦ ?_))
  · unfold growingDensityPinnedReferenceBranchFactor
    split <;> positivity
  · unfold growingDensityPinnedFixedSignMarkFactor
    positivity

private theorem growingDensityPinnedRowProduct_pos (r : Fin (n+1)) (transverse : Bool)
    (a : Fin (n+1) → ℕ) {q : ℝ} (hq : 0 ≤ q) (x : Fin n → ℝ)
    (κ : OpenPathEdgeAssignment n) :
    0 < ∏ i, growingDensityPinnedFixedSignRowFactor W r transverse a q x κ i := by
  refine Finset.prod_pos fun i _ ↦ ?_
  unfold growingDensityPinnedFixedSignRowFactor
  refine maskedReferenceLocalMinor_pos _ (one_mem_openPathSlots i) _ _ ?_ hq
    (center_notMem_kernelOrientationSlots κ i)
  unfold growingDensityPinnedReferenceBeta
  split <;> positivity

private theorem growingDensityPinnedFixedSignTableWeight_le (r : Fin (n+1)) (transverse : Bool)
    (κ : OpenPathEdgeAssignment n) {q : ℝ} (hq : 0 ≤ q) (x y : Fin n → ℝ) (T : KernelFullTable n) :
    growingDensityPinnedFixedSignTableWeight W r transverse κ q x T ≤
      Real.exp (18*∑ i, |x i-y i|)*growingDensityPinnedFixedSignTableWeight W r transverse κ q y T := by
  let d := ∑ i, |x i-y i|
  let a := growingDensityPinnedTableCapacity W r T.1
  let E (i : Fin (n+1)) := kernelOrientationSlots κ i
  let β := growingDensityPinnedReferenceBeta W r transverse a
  let P (y : Fin n → ℝ) := ∏ i, growingDensityPinnedFixedSignRowFactor W r transverse a q y κ i
  have hβ (i : Fin (n+1)) : 0 ≤ β i := by
    unfold β growingDensityPinnedReferenceBeta
    split <;> positivity
  have hRef := openPathReferenceTerm_le x y hq (β := β) (E := E)
    (center_notMem_kernelOrientationSlots κ) hβ
  change openPathPrefactorMass x*P x ≤ Real.exp (16*d)*(openPathPrefactorMass y*P y) at hRef
  have hM : openPathPrefactorMass y ≤ Real.exp (2*d)*openPathPrefactorMass x := by
    simpa only [d, abs_sub_comm (y _)] using openPathPrefactorMass_le y x
  have hP : P x ≤ Real.exp (18*d)*P y := by
    apply le_of_mul_le_mul_left _ (openPathPrefactorMass_pos x)
    calc
      _ ≤ Real.exp (16*d)*(openPathPrefactorMass y*P y) := hRef
      _ ≤ Real.exp (16*d)*(Real.exp (2*d)*openPathPrefactorMass x*P y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM
          (growingDensityPinnedRowProduct_pos (W := W) r transverse a hq y κ).le) (Real.exp_nonneg _)
      _ = _ := by rw [show 18*d=16*d+2*d by ring, Real.exp_add]; ring
  have h := mul_le_mul_of_nonneg_left hP
    (growingDensityPinnedTableConstant_nonneg (W := W) r transverse κ hq T)
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
  dsimp only [a, P] at h
  simpa only [d, mul_assoc, mul_left_comm] using h

/-- `exp(H) * D_r * Ψ` for the indicated branch of the pinned law. -/
def growingDensityPinnedBranchPrefactor (W : ℕ) (r : Fin (n+1))
    (transverse : Bool) (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  growingDensityPinnedMassFactor r x *
    ∑ κ : OpenPathEdgeAssignment n, growingDensityPinnedFixedSignTableNormalizer W r transverse κ q x

private theorem growingDensityPinnedFixedSignTableNormalizer_pos (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) (κ : OpenPathEdgeAssignment n) {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hq' : q ≤ 1-δ) (hlarge : 12 ≤ δ*(W:ℝ)) (x : Fin n → ℝ) :
    0 < growingDensityPinnedFixedSignTableNormalizer W r transverse κ q x := by
  let d := ∑ i, |x i|
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hx (i : Fin n) : |x i| ≤ d := Finset.single_le_sum
    (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  have h := growingDensityPinnedFixedSignTableNormalizer_lower hW r transverse κ q δ d hq hδ hq'
    hlarge hd x hx
  exact (show 0 < growingDensityPinnedFixedSignNormalizerLower W n δ d by
    unfold growingDensityPinnedFixedSignNormalizerLower; positivity).trans_le h

theorem growingDensityPinnedBranchPrefactor_pos (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ)
    (hlarge : 12 ≤ δ*(W:ℝ)) (x : Fin n → ℝ) :
    0 < growingDensityPinnedBranchPrefactor W r transverse q x := by
  apply mul_pos (growingDensityPinnedMassFactor_pos r x)
  let κ₀ : OpenPathEdgeAssignment n := ⟨Fin.castSucc, fun _ ↦ Or.inl rfl⟩
  have h (κ : OpenPathEdgeAssignment n) := growingDensityPinnedFixedSignTableNormalizer_pos
    hW r transverse κ hq hδ hq' hlarge x
  exact (h κ₀).trans_le (Finset.single_le_sum (fun κ _ ↦ (h κ).le) (Finset.mem_univ κ₀))

theorem growingDensityPinnedBranchPrefactor_le (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ)
    (hlarge : 12 ≤ δ*(W:ℝ)) (x y : Fin n → ℝ) :
    growingDensityPinnedBranchPrefactor W r transverse q x ≤
      Real.exp (20*∑ i, |x i-y i|)*growingDensityPinnedBranchPrefactor W r transverse q y := by
  let d := ∑ i, |x i-y i|
  let S (z : Fin n → ℝ) := ∑ κ : OpenPathEdgeAssignment n,
    growingDensityPinnedFixedSignTableNormalizer W r transverse κ q z
  have hS₀ : 0 ≤ S x := Finset.sum_nonneg fun κ _ ↦ (growingDensityPinnedFixedSignTableNormalizer_pos
    hW r transverse κ hq hδ hq' hlarge x).le
  have hS : S x ≤ Real.exp (18*d)*S y := by
    unfold S growingDensityPinnedFixedSignTableNormalizer
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro κ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ ↦ growingDensityPinnedFixedSignTableWeight_le r transverse κ hq x y T
  change growingDensityPinnedMassFactor r x*S x ≤ Real.exp (20*d)*(growingDensityPinnedMassFactor r y*S y)
  calc
    _ ≤ (Real.exp (2*d)*growingDensityPinnedMassFactor r y)*(Real.exp (18*d)*S y) :=
      mul_le_mul (growingDensityPinnedMassFactor_le r x y) hS hS₀
        (mul_nonneg (Real.exp_nonneg _) (growingDensityPinnedMassFactor_pos r y).le)
    _ = _ := by rw [show 20*d=2*d+18*d by ring, Real.exp_add]; ring

theorem log_growingDensityPinnedBranchPrefactor_sub_le (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ)
    (hlarge : 12 ≤ δ*(W:ℝ)) (x y : Fin n → ℝ) :
    Real.log (growingDensityPinnedBranchPrefactor W r transverse q x)-
      Real.log (growingDensityPinnedBranchPrefactor W r transverse q y) ≤ 20*∑ i, |x i-y i| := by
  have h := Real.log_le_log (growingDensityPinnedBranchPrefactor_pos hW r transverse hq hδ hq' hlarge x)
    (growingDensityPinnedBranchPrefactor_le hW r transverse hq hδ hq' hlarge x y)
  rw [Real.log_mul (Real.exp_ne_zero _)
    (growingDensityPinnedBranchPrefactor_pos hW r transverse hq hδ hq' hlarge y).ne', Real.log_exp] at h
  linarith only [h]

theorem log_growingDensityPinnedBranchPrefactor_coordinate_sub_le (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ)
    (hlarge : 12 ≤ δ*(W:ℝ)) (x : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    Real.log (growingDensityPinnedBranchPrefactor W r transverse q x)-
      Real.log (growingDensityPinnedBranchPrefactor W r transverse q (openPathCoordinateShift x i a)) ≤ 20*|a| := by
  have h (j : Fin n) : |x j-openPathCoordinateShift x i a j| = if j=i then |a| else 0 := by
    by_cases hj : j = i
    · subst j
      simp [openPathCoordinateShift_at]
    · rw [openPathCoordinateShift_off x a hj, sub_self, abs_zero, ite_eq_right hj]
  have hLog := log_growingDensityPinnedBranchPrefactor_sub_le hW r transverse hq hδ hq' hlarge x
    (openPathCoordinateShift x i a)
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hLog
  exact hLog

theorem continuous_log_growingDensityPinnedBranchPrefactor (hW : 2 ≤ W) (r : Fin (n+1))
    (transverse : Bool) {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hq' : q ≤ 1-δ)
    (hlarge : 12 ≤ δ*(W:ℝ)) :
    Continuous (fun x ↦ Real.log (growingDensityPinnedBranchPrefactor W r transverse q x)) := by
  let f (x : Fin n → ℝ) := Real.log (growingDensityPinnedBranchPrefactor W r transverse q x)
  have h : LipschitzWith (20*(n:ℝ≥0)) f := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have hXY := log_growingDensityPinnedBranchPrefactor_sub_le hW r transverse hq hδ hq' hlarge x y
    have hYX := log_growingDensityPinnedBranchPrefactor_sub_le hW r transverse hq hδ hq' hlarge y x
    simp_rw [abs_sub_comm (y _)] at hYX
    rw [Real.norm_eq_abs]
    have hSum : ∑ i, |x i-y i| ≤ (n:ℝ)*‖x-y‖ := by
      calc
        _ ≤ ∑ _ : Fin n, ‖x-y‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
        _ = _ := by simp [nsmul_eq_mul]
    have hAbs : |f x-f y| ≤ 20*∑ i, |x i-y i| := by
      apply abs_le.mpr
      refine ⟨?_, hXY⟩
      dsimp only [f]
      linarith only [hYX]
    refine hAbs.trans ?_
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left hSum (by norm_num)
  exact h.continuous

end NHBandPoisson
