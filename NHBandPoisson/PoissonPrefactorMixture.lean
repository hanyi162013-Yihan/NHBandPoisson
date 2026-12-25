module

public import NHBandPoisson.PoissonPrefactorLine

/-! On nonincident edges the exceptional factor is constant along a coordinate line.
The remaining derivative is a convex combination for every location of the pin. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probe_vertex_off (r : Fin (n+1)) (i : Fin n) (hl : i.succ ≠ r) (hr : i.castSucc ≠ r)
    (y : Fin n → ℝ) (s : ℝ) :
    openPathVertexRatio (openPathCoordinateShift y i s) r = openPathVertexRatio y r := by
  unfold openPathVertexRatio openPathVertexLeft openPathVertexRight
  congr 2
  · congr 1
    funext j
    by_cases h : j=i
    · subst j
      simp [hl]
    · rw [openPathCoordinateShift_off y s h]
  · funext j
    by_cases h : j=i
    · subst j
      simp [hr]
    · rw [openPathCoordinateShift_off y s h]

private theorem growingDensityLogShift_eq_coordinate {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    growingDensityLogShift y i t=openPathCoordinateShift y i t := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [growingDensityLogShift, openPathCoordinateShift_at]
  · simp [growingDensityLogShift, openPathCoordinateShift_off y t hj, hj]

private theorem growingDensityPinnedBranchPrefactor_eq_tableSum {W n : ℕ} (r : Fin (n+1))
    (b : Bool) (q : ℝ) (y : Fin n → ℝ) :
    growingDensityPinnedBranchPrefactor W r b q y =
      growingDensityPinnedMassFactor r y*growingDensityPinnedTableBranchSum W r b q y := by
  unfold growingDensityPinnedBranchPrefactor growingDensityPinnedTableBranchSum
    growingDensityPinnedFixedTableBranchMass growingDensityPinnedFixedSignTableNormalizer
  rw [Finset.sum_comm]

private theorem hasDerivAt_openPathCoordinateShift_apply_zero {n : ℕ} (y : Fin n → ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t ↦ openPathCoordinateShift y i t j) (if j=i then 1 else 0) 0 := by
  by_cases h : j=i
  · subst j
    simpa using (hasDerivAt_id (0:ℝ)).const_add (y i)
  · simpa only [openPathCoordinateShift_off y _ h, ite_eq_right h] using hasDerivAt_const (0:ℝ) (y j)

private theorem hasDerivAt_growingDensityPinnedMassExponent_zero {n : ℕ}
    (r : Fin (n+1)) (i : Fin n) (y : Fin n → ℝ) :
    HasDerivAt (fun t ↦ growingDensityPinnedMassExponent r (openPathCoordinateShift y i t))
      (growingDensityPinnedMassSlope (growingDensityPathOffset r.val i)) 0 := by
  have h (j : Fin n) : HasDerivAt
      (fun t ↦ if j.val<r.val then openPathCoordinateShift y i t j else -openPathCoordinateShift y i t j)
      (if j=i then (if i.val<r.val then (1:ℝ) else -1) else 0) 0 := by
    by_cases hji : j=i
    · subst j
      by_cases hi : i.val<r.val
      · simpa [hi] using hasDerivAt_openPathCoordinateShift_apply_zero y i i
      · simp only [hi, ↓reduceIte]
        have hneg := (hasDerivAt_openPathCoordinateShift_apply_zero y i i).neg
        change HasDerivAt (-(fun t ↦ openPathCoordinateShift y i t i)) (-1) 0
        simpa only [ite_true] using hneg
    · simp only [hji, ↓reduceIte, openPathCoordinateShift_off y _ hji]
      exact hasDerivAt_const 0 _
  have h' := (HasDerivAt.fun_sum (u:=Finset.univ) fun j _ ↦ h j).div_const 2
  have hOff : growingDensityPathOffset r.val i<0 ↔ i.val<r.val := by
    unfold growingDensityPathOffset
    omega
  unfold growingDensityPinnedMassExponent growingDensityPinnedMassSlope
  rw [if_congr hOff rfl rfl]
  by_cases hi : i.val<r.val <;>
    simpa [Finset.sum_ite_eq', hi] using h'

theorem probe_branch_score_off (k : ℕ) {n : ℕ}
    (r : Fin (n+2)) (b : Bool) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (i : Fin (n+1)) (hl : i.succ ≠ r) (hr : i.castSucc ≠ r)
    (y : Fin (n+1) → ℝ) :
    growingDensityPinnedBranchPrefactorScore k r b q i y =
      growingDensityPinnedMassSlope (growingDensityPathOffset r.val i) +
        growingDensityPinnedBranchLogScore (k+2) r b q y i := by
  let F := growingDensityPinnedTableBranchSum (k+2) r b q
  let X (t : ℝ) := openPathCoordinateShift y i t
  have hTwo : 2 ≤ k+2 := by omega
  have hWt : 12 ≤ δ*((k+2:ℕ):ℝ) := by exact_mod_cast hWide
  have hF (z : Fin (n+1) → ℝ) : 0 < F z := by
    have h := growingDensityPinnedBranchPrefactor_pos hTwo r b hq.1 hδ hq.2 hWt z
    rw [growingDensityPinnedBranchPrefactor_eq_tableSum] at h
    exact pos_of_mul_pos_right h (growingDensityPinnedMassFactor_pos _ _).le
  have hRaw := hasDerivAt_growingDensityPinnedRawBranchSum_logScore hTwo r b q hq.1 y i (hF y)
  have hConstant : 0 < kernelReferenceConstant (k+2) (n+1) q :=
    kernelReferenceConstant_pos (by omega) _ _
  have hFE (z : Fin (n+1) → ℝ) :
      growingDensityPinnedRawBranchSum (k+2) r b q z=kernelReferenceConstant (k+2) (n+1) q*F z := by
    rw [growingDensityPinnedRawBranchSum_eq_reference hTwo]
    unfold F growingDensityPinnedTableBranchSum growingDensityPinnedFixedTableBranchMass
      growingDensityPinnedFixedSignTableNormalizer
    rw [Finset.sum_comm]
  simp_rw [growingDensityLogShift_eq_coordinate, hFE, Real.log_mul hConstant.ne' (hF _).ne'] at hRaw
  have hT : HasDerivAt (fun t ↦ Real.log (F (X t)))
      (growingDensityPinnedBranchLogScore (k+2) r b q y i) 0 := by
    convert hRaw.sub_const (Real.log (kernelReferenceConstant (k+2) (n+1) q)) using 1
    funext t
    change Real.log (F (X t)) =
      Real.log (kernelReferenceConstant (k+2) (n+1) q)+Real.log (F (X t))-
        Real.log (kernelReferenceConstant (k+2) (n+1) q)
    ring
  have hV : HasDerivAt (fun t ↦ Real.log (openPathVertexRatio (X t) r)) 0 0 := by
    simp_rw [X,probe_vertex_off r i hl hr]
    exact hasDerivAt_const _ _
  have hH := hasDerivAt_growingDensityPinnedMassExponent_zero r i y
  have h := (hH.add hV).add hT
  have he (t : ℝ) :
      Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q (X t)) =
        growingDensityPinnedMassExponent r (X t)+Real.log (openPathVertexRatio (X t) r)+
          Real.log (F (X t)) := by
    rw [growingDensityPinnedBranchPrefactor_eq_tableSum,
      Real.log_mul (growingDensityPinnedMassFactor_pos _ _).ne' (hF _).ne']
    unfold growingDensityPinnedMassFactor
    rw [Real.log_mul (Real.exp_pos _).ne' (openPathVertexRatio_pos _ _).ne', Real.log_exp]
  unfold growingDensityPinnedBranchPrefactorScore
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y (by
    change DifferentiableAt ℝ (fun t ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q (X t))) 0
    simp_rw [he]
    exact h.differentiableAt)]
  change deriv (fun t ↦ Real.log (growingDensityPinnedBranchPrefactor (k+2) r b q (X t))) 0 = _
  simp_rw [he]
  have hAdd : (fun t ↦ growingDensityPinnedMassExponent r (X t)+
      Real.log (openPathVertexRatio (X t) r)+Real.log (F (X t))) =
      ((fun t ↦ growingDensityPinnedMassExponent r (openPathCoordinateShift y i t))+
        (fun t ↦ Real.log (openPathVertexRatio (openPathCoordinateShift y i t) r)))+
        (fun t ↦ Real.log (F (X t))) := by
    funext t
    rfl
  rw [hAdd]
  simpa only [openPathCoordinateShift_zero,add_zero] using h.deriv


theorem probe_marginal_score_off (k : ℕ) (r : Fin (n+2)) {q δ : ℝ} (hδ : 0<δ)
    (hq : q ∈ Icc 0 (1-δ)) (hw : 12 ≤ δ*((k:ℝ)+2)) (i : Fin (n+1))
    (hl : i.succ ≠ r) (hr : i.castSucc ≠ r) (y : Fin (n+1) → ℝ) {ε : ℝ}
    (h : ∀ b, |growingDensityPinnedBranchLogScore (k+2) r b q y i| ≤ ε) :
    |growingDensityPinnedMarginalScore k r q i y -
      growingDensityPinnedMassSlope (growingDensityPathOffset r.val i)| ≤ ε := by
  let t := growingDensityIncrementTilt r q y
  let v := growingDensityPinnedBranchRatio k r q y
  let I (a : ℕ) := growingDensityPinBetaMoment k a t
  let Z := I 0+v*I 1
  let a := (1+v)*I 1/Z
  have ht : growingDensityPinnedTiltScore r q i y = 0 := by
    unfold growingDensityPinnedTiltScore
    rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y
      (differentiableAt_growingDensityIncrementTilt_coordinate r q y i 0)]
    simp_rw [growingDensityIncrementTilt,probe_vertex_off r i hl hr]
    exact deriv_const _ _
  have hpos (b : Bool) := growingDensityPinnedBranchPrefactor_pos (show 2≤k+2 by omega)
    r b hq.1 hδ hq.2 (by exact_mod_cast hw) y
  have hv : 0 < 1+v := by
    unfold v growingDensityPinnedBranchRatio
    rw [add_sub_cancel]
    exact div_pos (hpos false) (hpos true)
  have hi : 0 < I 1 := growingDensityPinBetaMoment_pos _ _ _
  have hi' : 0 < I 0-I 1 := growingDensityPinBetaMoment_sub_succ_pos k 0 t
  have hz : 0 < Z := by unfold Z; nlinarith only [hi',mul_pos hv hi]
  have ha : 0 ≤ a := (div_pos (mul_pos hv hi) hz).le
  have ha' : a ≤ 1 := (div_le_one hz).mpr (by unfold Z; linarith only [hi'])
  let S := fun b ↦ growingDensityPinnedBranchLogScore (k+2) r b q y i
  have he : growingDensityPinnedMarginalScore k r q i y -
      growingDensityPinnedMassSlope (growingDensityPathOffset r.val i) =
      (1-a)*S true+a*S false := by
    rw [growingDensityPinnedMarginalScore_eq k r hδ hq hw]
    dsimp only
    rw [ht,mul_zero,add_zero,probe_branch_score_off k r true hδ hq hw i hl hr,
      probe_branch_score_off k r false hδ hq hw i hl hr]
    unfold a Z I v t S
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ha'),abs_of_nonneg ha]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h true) (sub_nonneg.mpr ha'))
    (mul_le_mul_of_nonneg_left (h false) ha)).trans_eq (by ring)

end NHBandPoisson

