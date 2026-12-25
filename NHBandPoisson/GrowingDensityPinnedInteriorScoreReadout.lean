module

public import NHBandPoisson.GrowingDensityInteriorLogSlopeStability
public import NHBandPoisson.GrowingDensityFrozenPinDirectional
public import NHBandPoisson.GrowingDensityFiniteSignWindowPerron

/-! Separate the selected marked occupancy from each interior row
score, and identify the cancellation of the two frozen pair means. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def growingDensityInteriorDerivativeEdge {m : ℕ} (a : Fin m) (left : Bool) : Fin (m+1) :=
  if left then a.castSucc else a.succ

theorem growingDensityPinnedRowLogScore_eq_interiorUnit {W m : ℕ} (r : Fin (m+2))
    (q : ℝ) (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1))
    (a : Fin m) (left : Bool) (s : Fin (m+1) → Fin 2) :
    growingDensityPinnedRowLogScore W r true (growingDensityPinnedTableCapacity W r x.1)
      q y (kernelPathSignEquiv (m+1) s) (growingDensityInteriorDerivativeEdge a left) a.succ.castSucc =
      growingDensityInteriorUnitLogSlope q
        ((growingDensityPinnedTableCapacity W r x.1 a.succ.castSucc:ℝ)/W)
        (y a.castSucc) (y a.succ) left (s a.castSucc) (s a.succ) := by
  have hβ : 3/((growingDensityPinnedTableCapacity W r x.1 a.succ.castSucc:ℝ)/W)=
      3*(W:ℝ)/(growingDensityPinnedTableCapacity W r x.1 a.succ.castSucc:ℝ) := by
    rw [div_div_eq_mul_div]
  have hNeL : a.castSucc.castSucc≠a.castSucc.succ := by simp [Fin.ext_iff]
  have hNeR : a.succ≠a.castSucc := by simp [Fin.ext_iff]
  unfold growingDensityPinnedRowLogScore growingDensityMaskedRowLogScore growingDensityInteriorUnitLogSlope
  rw [openPathSlots_interior,kernelPathInterior_slots,
    show a.succ.castSucc=a.castSucc.succ from (Fin.succ_castSucc a).symm,openPathIncidentLog_succ,
    show a.castSucc.succ=a.succ.castSucc from Fin.succ_castSucc a,openPathIncidentLog_castSucc]
  simp_rw [growingDensity_unitTransfer_eq_maskedMinor,hβ]
  cases left
  · simp [growingDensityInteriorDerivativeEdge,growingDensityPinnedReferenceBeta,hNeR]
  · simp [growingDensityInteriorDerivativeEdge,growingDensityPinnedReferenceBeta,hNeL]

theorem abs_growingDensityInteriorUnitLogSlope_le_seven (q a x y : ℝ) (hq : 0≤q) (ha : 0≤a)
    (left : Bool) (i j : Fin 2) :
    |growingDensityInteriorUnitLogSlope q a x y left i j|≤7 := by
  unfold growingDensityInteriorUnitLogSlope
  simp_rw [growingDensity_unitTransfer_eq_maskedMinor]
  have h := abs_growingDensityMaskedRowLogScore_le Finset.univ (kernelIncomingSlots i ∪ kernelOutgoingSlots j)
    (Finset.mem_univ _) (by simp [one_notMem_kernelIncomingSlots,one_notMem_kernelOutgoingSlots])
    x y (3/a) q (if left then 1 else 0) (if left then 0 else 1) (by positivity) hq
  cases left <;> simpa [growingDensityMaskedRowLogScore] using h

theorem growingDensityFrozenInteriorUnitScore_eq_frozenLogPartial {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (left : Bool) (i j : Fin 2) :
    growingDensityInteriorUnitLogSlope q (1-q) 0 0 left i j =
      deriv (fun t : ℝ ↦ Real.log (growingDensityFrozenPinTransfer q
        (if left then t else 0) (if left then 0 else t) i j)) 0 := by
  let b := (1-q)/3
  let U (t : ℝ) := kernelInteriorTransfer q (1-q) 1 1 (if left then t else 0) (if left then 0 else t) i j
  have hb : 0<b := by unfold b; linarith
  have hu (t : ℝ) : 0<U t := growingDensity_unitTransfer_pos _ _ _ _ hq (by linarith) _ _
  have h (t : ℝ) : growingDensityFrozenPinTransfer q (if left then t else 0) (if left then 0 else t) i j=b*U t := by
    fin_cases i <;> fin_cases j <;>
      norm_num [growingDensityFrozenPinTransfer,kernelInteriorTransfer,U,b,
        Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
  have hLeft :
      growingDensityInteriorUnitLogSlope q (1-q) 0 0 left i j=
        deriv (fun t ↦ Real.log (U t)) 0 := by
    cases left <;> simp [growingDensityInteriorUnitLogSlope,U]
  rw [hLeft]
  simp_rw [h,Real.log_mul hb.ne' (hu _).ne']
  rw [deriv_const_add]

theorem growingDensityPerronPairExpectation_add (q : ℝ) (f g : Fin 2 → Fin 2 → ℝ) :
    growingDensityPerronPairExpectation q (fun i j ↦ f i j+g i j) =
      growingDensityPerronPairExpectation q f+growingDensityPerronPairExpectation q g := by
  unfold growingDensityPerronPairExpectation
  dsimp only
  simp_rw [mul_add,Finset.sum_add_distrib,add_div]

theorem growingDensityFrozenInteriorUnitPerronScores_add_zero {q : ℝ} (hq : 0≤q) (hq' : q<1) :
    growingDensityPerronPairExpectation q (growingDensityInteriorUnitLogSlope q (1-q) 0 0 true)+
      growingDensityPerronPairExpectation q (growingDensityInteriorUnitLogSlope q (1-q) 0 0 false)=0 := by
  rw [← growingDensityPerronPairExpectation_add]
  simp_rw [growingDensityFrozenInteriorUnitScore_eq_frozenLogPartial hq hq']
  exact growingDensityFrozenPinLogSlope_perron_mean_zero hq hq'

end NHBandPoisson
