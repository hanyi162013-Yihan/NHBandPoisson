module

public import NHBandPoisson.CriticalRingLogEdgeOffsets

/-! Quantitative coordinate geometry for the split used in Gaussian refreshes. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem ringScaledLogIncrementVector_ringCoordinateSplit_symm
    {ι : Type*} [Fintype ι] {L : ℕ} {W : ℝ} (hW : 0 < W)
    (i : Fin L) (j : ι → Fin L) (v : RingIncrements L) (hv : 0 < v.val i)
    (p : ℝ × RingCoordinateKernel i) :
    let T := ringCoordinateSplit i v hv.ne' (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    ringScaledLogIncrementVector W j (T.symm p) =
      p.1 • WithLp.toLp 2 (fun a ↦ v.val (j a)/v.val i)+ringScaledLogIncrementVector W j p.2.val := by
  intro T
  ext a
  change Real.sqrt W*((T.symm p).val (j a)) =
    p.1*(v.val (j a)/v.val i)+Real.sqrt W*p.2.val.val (j a)
  rw [show T.symm p = p.2.val+(p.1/(Real.sqrt W*v.val i)) • v from
    ringCoordinateSplit_symm_apply _ _ _ _ _ _]
  change Real.sqrt W*(p.2.val.val (j a)+(p.1/(Real.sqrt W*v.val i))*v.val (j a)) = _
  field_simp [(Real.sqrt_pos.mpr hW).ne',hv.ne']
  ring

theorem sum_abs_ringCoordinateSplit_symm_sub_residual_le {L : ℕ} {c : ℝ} (hc : 0 < c)
    (i : Fin L) (v : RingIncrements L) (hv : 0 < v.val i)
    {D : ℝ} (hNorm : (∑ j, |v.val j|) ≤ D*v.val i) (p : ℝ × RingCoordinateKernel i) :
    let T := ringCoordinateSplit i v hv.ne' c hc.ne'
    (∑ j, |(T.symm p).val j-p.2.val.val j|) ≤ D*|p.1|/c := by
  intro T
  let s := p.1/(c*v.val i)
  have hEq (j : Fin L) : (T.symm p).val j-p.2.val.val j = s*v.val j := by
    rw [show T.symm p = p.2.val+s • v from ringCoordinateSplit_symm_apply _ _ _ _ _ _]
    change p.2.val.val j+s*v.val j-p.2.val.val j = _
    ring
  simp_rw [hEq,abs_mul,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hNorm (abs_nonneg _)).trans_eq ?_
  dsimp [s]
  rw [abs_div,abs_of_pos (mul_pos hc hv)]
  field_simp [hc.ne',hv.ne']

end NHBandPoisson
