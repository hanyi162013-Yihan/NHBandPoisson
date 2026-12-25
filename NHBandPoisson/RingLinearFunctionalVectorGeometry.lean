module

public import NHBandPoisson.RingLinearFunctionalGaussianLimit

/-! Reconstruction of a finite linear readout after splitting off
one coordinate, with an exact bound on the change in ring increments. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem sum_abs_linearFunctionalSplit_symm_sub_residual {L : ℕ}
    (D : RingIncrements L →L[ℝ] ℝ) (v : RingIncrements L) (hV : 0 < D v)
    {c : ℝ} (hc : 0 < c) (p : ℝ × ↥D.ker) :
    let T := linearFunctionalSplit D v hV.ne' c hc.ne'
    (∑ j, |(T.symm p).val j-p.2.val.val j|) =
      |p.1| * ((∑ j, |v.val j|)/(c*D v)) := by
  intro T
  have h (j : Fin L) :
      (T.symm p).val j-p.2.val.val j = (p.1/(c*D v))*v.val j := by
    rw [show T.symm p = p.2.val+(p.1/(c*D v)) • v from linearFunctionalSplit_symm_apply _ _ _ _ _ _]
    change p.2.val.val j+(p.1/(c*D v))*v.val j-p.2.val.val j = _
    ring
  simp_rw [h,abs_mul,← Finset.mul_sum,abs_div,abs_of_pos (mul_pos hc hV)]
  rw [div_mul_eq_mul_div,mul_div_assoc]

theorem ringScaledLinearFunctionalVector_linearFunctionalSplit_symm {L : ℕ} {ι : Type*}
    (D : ι → RingIncrements L →L[ℝ] ℝ) (i : ι) (v : RingIncrements L) (hV : 0 < D i v)
    {c : ℝ} (hc : 0 < c) (p : ℝ × ↥(D i).ker) :
    let T := linearFunctionalSplit (D i) v hV.ne' c hc.ne'
    let Z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ D j v / D i v)
    ringScaledLinearFunctionalVector c D (T.symm p) = p.1 • Z+ringScaledLinearFunctionalVector c D p.2.val := by
  intro T Z
  ext j
  change c*D j (T.symm p) = p.1*(D j v / D i v)+c*D j p.2.val
  rw [show T.symm p = p.2.val+(p.1/(c*D i v)) • v from linearFunctionalSplit_symm_apply _ _ _ _ _ _,
    map_add,map_smul,smul_eq_mul]
  field_simp [hc.ne',hV.ne']
  ring

end NHBandPoisson
