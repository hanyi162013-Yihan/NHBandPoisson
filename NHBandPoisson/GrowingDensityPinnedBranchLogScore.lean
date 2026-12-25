module

public import NHBandPoisson.GrowingDensityPinnedRowLogScore
public import NHBandPoisson.GrowingDensityPinnedRawBranchTypicalComparison

/-! The derivative of each actual branch sum is its weighted mean
of the two incident row log slopes. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def growingDensityPinnedFixedSignTableScore (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (y : Fin n → ℝ) (x : KernelFullTable n) (e : Fin n) : ℝ :=
  let A := growingDensityPinnedTableCapacity W r x.1
  growingDensityPinnedRowLogScore W r b A q y κ e e.castSucc+
    growingDensityPinnedRowLogScore W r b A q y κ e e.succ

theorem abs_growingDensityPinnedFixedSignTableScore_le (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (κ : OpenPathEdgeAssignment n) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ)
    (x : KernelFullTable n) (e : Fin n) :
    |growingDensityPinnedFixedSignTableScore W r b κ q y x e|≤14 := by
  unfold growingDensityPinnedFixedSignTableScore
  exact (abs_add_le _ _).trans ((add_le_add (abs_growingDensityPinnedRowLogScore_le W r b _
    q hq y κ e e.castSucc) (abs_growingDensityPinnedRowLogScore_le W r b _ q hq y κ e e.succ)).trans_eq (by norm_num))

theorem hasDerivAt_growingDensityPinnedFixedSignTableWeight_logShift (W : ℕ) (r : Fin (n+1))
    (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (hq : 0≤q)
    (y : Fin n → ℝ) (x : KernelFullTable n) (e : Fin n) :
    HasDerivAt (fun t : ℝ ↦ growingDensityPinnedFixedSignTableWeight W r b κ q (growingDensityLogShift y e t) x)
      (growingDensityPinnedFixedSignTableWeight W r b κ q y x *
        growingDensityPinnedFixedSignTableScore W r b κ q y x e) 0 := by
  let A := growingDensityPinnedTableCapacity W r x.1
  let U (t : ℝ) := growingDensityPinnedFixedSignRowFactor W r b A q (growingDensityLogShift y e t) κ
  let U₀ := growingDensityPinnedFixedSignRowFactor W r b A q y κ
  let V := growingDensityPinnedRowLogScore W r b A q y κ e
  let H := growingDensityPinnedTableReferenceWeight W r q x *
    (growingDensityPinnedReferenceBranchFactor W r b A * ∏ f,growingDensityPinnedFixedSignMarkFactor W r κ x f)
  have hU₀ : U 0=U₀ := by simp [U,U₀]
  have hU (t : ℝ) (i : Fin (n+1)) : 0<U t i :=
    growingDensityPinnedFixedSignRowFactor_pos W r b A q hq _ κ i
  have hLog (i : Fin (n+1)) : HasDerivAt (fun t : ℝ ↦ Real.log (U t i)) (V i) 0 :=
    hasDerivAt_growingDensityPinnedRowLogScore W r b A q hq y κ e i
  have hProd : (fun t : ℝ ↦ Real.exp (∑ i,Real.log (U t i)))=(fun t : ℝ ↦ ∏ i,U t i) := by
    funext t
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hU t i)
  have hP := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ ↦ hLog i)).exp
  have hD : HasDerivAt (fun t : ℝ ↦ ∏ i,U t i) ((∏ i,U₀ i)*(∑ i,V i)) 0 := by
    rw [hProd] at hP
    have he := congrFun hProd 0
    change Real.exp (∑ i,Real.log (U 0 i))=∏ i,U 0 i at he
    rw [he,hU₀] at hP
    exact hP
  have hV (i : Fin (n+1)) :
      V i=(if i=e.castSucc then V e.castSucc else 0)+(if i=e.succ then V e.succ else 0) := by
    have hn : e.succ≠e.castSucc := by simp [Fin.ext_iff]
    by_cases h₁ : i=e.castSucc
    · subst i; simp [Ne.symm hn]
    · by_cases h₂ : i=e.succ
      · subst i; simp [hn]
      · simpa only [ite_eq_right h₁,ite_eq_right h₂,add_zero] using
          growingDensityPinnedRowLogScore_eq_zero_of_not_incident W r b A q y κ e i h₂ h₁
  have hSum : (∑ i,V i)=V e.castSucc+V e.succ := by
    conv_lhs => arg 2; ext i; rw [hV]
    simp [Finset.sum_add_distrib]
  rw [hSum] at hD
  convert hD.const_mul H using 1
  · funext t
    change _=H*(∏ i,U t i)
    unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor H U
    ring
  · change _*(V e.castSucc+V e.succ)=_
    unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor H U₀
    ring

private theorem growingDensityPinnedFixedSignTableWeight_nonneg (W : ℕ) (r : Fin (n+1))
    (b : Bool) (κ : OpenPathEdgeAssignment n) (q : ℝ) (hq : 0≤q)
    (y : Fin n → ℝ) (x : KernelFullTable n) :
    0≤growingDensityPinnedFixedSignTableWeight W r b κ q y x := by
  unfold growingDensityPinnedFixedSignTableWeight growingDensityPinnedFixedSignTableFactor
    growingDensityPinnedTableReferenceWeight kernelReferenceTableProduct
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (by unfold kernelPoissonWeight; positivity)
      (kernelMultinomialWeight_nonneg _ _)
  · apply mul_nonneg
    · apply mul_nonneg
      · unfold growingDensityPinnedReferenceBranchFactor
        split <;> positivity
      · exact Finset.prod_nonneg fun e _ ↦ by unfold growingDensityPinnedFixedSignMarkFactor; positivity
    · exact Finset.prod_nonneg fun i _ ↦ (growingDensityPinnedFixedSignRowFactor_pos W r b _ q hq y κ i).le

def growingDensityPinnedBranchScoreNumerator (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (q : ℝ) (y : Fin n → ℝ) (e : Fin n) : ℝ :=
  ∑ x∈growingDensityPinnedFeasibleTables W r,∑ κ : OpenPathEdgeAssignment n,
    growingDensityPinnedFixedSignTableWeight W r b κ q y x *
      growingDensityPinnedFixedSignTableScore W r b κ q y x e

def growingDensityPinnedBranchLogScore (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (q : ℝ) (y : Fin n → ℝ) (e : Fin n) : ℝ :=
  growingDensityPinnedBranchScoreNumerator W r b q y e/growingDensityPinnedTableBranchSum W r b q y

theorem hasDerivAt_growingDensityPinnedTableBranchSum_logShift (W : ℕ) (r : Fin (n+1))
    (b : Bool) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (e : Fin n) :
    HasDerivAt (fun t : ℝ ↦ growingDensityPinnedTableBranchSum W r b q (growingDensityLogShift y e t))
      (growingDensityPinnedBranchScoreNumerator W r b q y e) 0 := by
  exact HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun κ _ ↦
    hasDerivAt_growingDensityPinnedFixedSignTableWeight_logShift W r b κ q hq y x e

theorem growingDensityPinnedTableBranchSum_pos {W : ℕ} (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (q δ D : ℝ) (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ)
    (hδW : 12≤δ*(W:ℝ)) (hD : 0≤D) (y : Fin n → ℝ) (hy : ∀ e,|y e|≤D) :
    0<growingDensityPinnedTableBranchSum W r b q y := by
  have h (κ : OpenPathEdgeAssignment n) : 0<growingDensityPinnedFixedSignTableNormalizer W r b κ q y :=
    (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
      0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le
      (growingDensityPinnedFixedSignTableNormalizer_lower hW r b κ q δ D hq hδ hq' hδW hD y hy)
  unfold growingDensityPinnedTableBranchSum growingDensityPinnedFixedTableBranchMass
  rw [Finset.sum_comm]
  exact (h (kernelBalancedOrientation n)).trans_le
    (Finset.single_le_sum (fun κ _ ↦ (h κ).le) (Finset.mem_univ _))

theorem hasDerivAt_growingDensityPinnedRawBranchSum_logScore {W : ℕ} (hW : 2≤W)
    (r : Fin (n+1)) (b : Bool) (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (e : Fin n)
    (hZ : 0<growingDensityPinnedTableBranchSum W r b q y) :
    HasDerivAt (fun t : ℝ ↦ Real.log (growingDensityPinnedRawBranchSum W r b q (growingDensityLogShift y e t)))
      (growingDensityPinnedBranchLogScore W r b q y e) 0 := by
  let K := kernelReferenceConstant W n q
  have hK : 0<K := kernelReferenceConstant_pos (by omega) n q
  have h (v : Fin n → ℝ) : growingDensityPinnedRawBranchSum W r b q v=
      K*growingDensityPinnedTableBranchSum W r b q v := by
    rw [growingDensityPinnedRawBranchSum_eq_reference hW]
    unfold growingDensityPinnedTableBranchSum growingDensityPinnedFixedTableBranchMass
      growingDensityPinnedFixedSignTableNormalizer
    rw [Finset.sum_comm]
  have hD := ((hasDerivAt_growingDensityPinnedTableBranchSum_logShift W r b q hq y e).const_mul K).log
    (by rw [growingDensityLogShift_zero]; exact (mul_pos hK hZ).ne')
  unfold growingDensityPinnedBranchLogScore
  rw [growingDensityLogShift_zero,mul_div_mul_left _ _ hK.ne'] at hD
  simpa only [h] using hD

theorem abs_growingDensityPinnedBranchLogScore_le (W : ℕ) (r : Fin (n+1)) (b : Bool)
    (q : ℝ) (hq : 0≤q) (y : Fin n → ℝ) (e : Fin n)
    (hZ : 0<growingDensityPinnedTableBranchSum W r b q y) :
    |growingDensityPinnedBranchLogScore W r b q y e|≤14 := by
  unfold growingDensityPinnedBranchLogScore
  rw [abs_div,abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  unfold growingDensityPinnedBranchScoreNumerator growingDensityPinnedTableBranchSum
    growingDensityPinnedFixedTableBranchMass
  simp_rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro x _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro κ _
  have h := growingDensityPinnedFixedSignTableWeight_nonneg W r b κ q hq y x
  rw [abs_mul,abs_of_nonneg h,mul_comm 14]
  exact mul_le_mul_of_nonneg_left (abs_growingDensityPinnedFixedSignTableScore_le W r b κ q hq y x e) h

end NHBandPoisson
