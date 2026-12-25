module

public import NHBandPoisson.GrowingDensityPinnedMarginalScoreApprox
public import NHBandPoisson.GrowingDensityPinnedBranchLogScore

/-! The non-table contribution to the local marginal score is explicit. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def growingDensityPinnedMassSlope (j : ℤ) : ℝ :=
  if j<0 then 1/2 else -1/2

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

theorem growingDensityPinnedBranchRatio_eq_raw (k : ℕ) {n : ℕ}
    (r : Fin (n+1)) (q : ℝ) (y : Fin n → ℝ) :
    growingDensityPinnedBranchRatio k r q y =
      growingDensityPinnedRawBranchSum (k+2) r false q y/
        growingDensityPinnedRawBranchSum (k+2) r true q y-1 := by
  rw [growingDensityPinnedRawBranchRatio_eq_reference (by omega)]
  unfold growingDensityPinnedBranchRatio
  rw [growingDensityPinnedBranchPrefactor_eq_tableSum, growingDensityPinnedBranchPrefactor_eq_tableSum,
    mul_div_mul_left _ _ (growingDensityPinnedMassFactor_pos r y).ne']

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

def growingDensityPinVertexSlope (a b : ℝ) (left right : Bool) : ℝ :=
  (if right then Real.exp b else 0)-(if left then Real.exp (-a) else 0)

private theorem hasDerivAt_openPathVertexRatio_incident {n : ℕ} (r : Fin (n+1))
    (l s : Fin n) (hl : l.succ=r) (hs : s.castSucc=r) (i : Fin n) (y : Fin n → ℝ) :
    HasDerivAt (fun t ↦ openPathVertexRatio (openPathCoordinateShift y i t) r)
      (growingDensityPinVertexSlope (y l) (y s) (decide (l=i)) (decide (s=i))) 0 := by
  let X (t : ℝ) := openPathCoordinateShift y i t
  have hL (t : ℝ) : openPathVertexLeft (X t) r=Real.exp (-X t l) :=
    hl ▸ openPathVertexLeft_succ (X t) l
  have hR (t : ℝ) : openPathVertexRight (X t) r=Real.exp (X t s) :=
    hs ▸ openPathVertexRight_castSucc (X t) s
  have hLeft := ((hasDerivAt_openPathCoordinateShift_apply_zero y i l).neg.exp).const_add 1
  have hRight := (hasDerivAt_openPathCoordinateShift_apply_zero y i s).exp
  have hD := hLeft.add hRight
  unfold openPathVertexRatio
  change HasDerivAt (fun t ↦ 1+openPathVertexLeft (X t) r+openPathVertexRight (X t) r) _ _
  simp_rw [hL,hR]
  simp only [openPathCoordinateShift_zero] at hD
  convert hD using 1
  unfold growingDensityPinVertexSlope
  by_cases hl' : l=i <;> by_cases hs' : s=i <;> simp [hl', hs', sub_eq_add_neg, add_comm]

theorem openPathVertexRatio_eq_two_incident {n : ℕ} (r : Fin (n+1))
    (l s : Fin n) (hl : l.succ=r) (hs : s.castSucc=r) (y : Fin n → ℝ) :
    openPathVertexRatio y r=1+Real.exp (-y l)+Real.exp (y s) := by
  have hL : openPathVertexLeft y r=Real.exp (-y l) := hl ▸ openPathVertexLeft_succ y l
  have hR : openPathVertexRight y r=Real.exp (y s) := hs ▸ openPathVertexRight_castSucc y s
  simp [openPathVertexRatio, hL, hR]

theorem growingDensityPinnedTiltScore_eq {n : ℕ} (r : Fin (n+2)) (q : ℝ)
    (l s : Fin (n+1)) (hl : l.succ=r) (hs : s.castSucc=r) (i : Fin (n+1)) (y : Fin (n+1) → ℝ) :
    growingDensityPinnedTiltScore r q i y =
      -(3*q)*growingDensityPinVertexSlope (y l) (y s) (decide (l=i)) (decide (s=i))/
        (openPathVertexRatio y r)^2 := by
  have hD := hasDerivAt_openPathVertexRatio_incident r l s hl hs i y
  have hP : openPathVertexRatio (openPathCoordinateShift y i 0) r ≠ 0 :=
    (openPathVertexRatio_pos _ _).ne'
  have h := (hasDerivAt_const (0:ℝ) (3*q)).div hD hP
  unfold growingDensityPinnedTiltScore growingDensityIncrementTilt
  rw [growingDensityPartialDeriv_eq_coordinate_deriv i _ y h.differentiableAt]
  exact h.deriv.trans (by simp [openPathCoordinateShift_zero, neg_mul])

theorem growingDensityPinnedBranchPrefactorScore_eq (k : ℕ) {n : ℕ}
    (r : Fin (n+2)) (b : Bool) {q δ : ℝ} (hδ : 0<δ) (hq : q∈Icc 0 (1-δ))
    (hWide : 12 ≤ δ*((k:ℝ)+2)) (l s : Fin (n+1)) (hl : l.succ=r) (hs : s.castSucc=r)
    (i : Fin (n+1)) (y : Fin (n+1) → ℝ) :
    growingDensityPinnedBranchPrefactorScore k r b q i y =
      growingDensityPinnedMassSlope (growingDensityPathOffset r.val i) +
        growingDensityPinVertexSlope (y l) (y s) (decide (l=i)) (decide (s=i))/openPathVertexRatio y r +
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
  have hV := (hasDerivAt_openPathVertexRatio_incident r l s hl hs i y).log
    (openPathVertexRatio_pos _ _).ne'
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
  simpa only [openPathCoordinateShift_zero] using h.deriv

end NHBandPoisson
