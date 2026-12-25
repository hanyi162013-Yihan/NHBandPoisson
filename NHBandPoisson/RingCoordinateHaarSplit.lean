module

public import NHBandPoisson.IncrementMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! Split the zero-sum ring space into a measured coordinate and the
hyperplane on which that coordinate vanishes. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

def ringCoordinateEval {L : ℕ} (j : Fin L) : RingIncrements L →ₗ[ℝ] ℝ where
  toFun y := y.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev RingCoordinateKernel {L : ℕ} (j : Fin L) := ↥(LinearMap.ker (ringCoordinateEval j))

@[simp] theorem ringCoordinateEval_apply {L : ℕ} (j : Fin L) (y : RingIncrements L) :
    ringCoordinateEval j y = y.val j := rfl

@[simp] theorem ringCoordinateKernel_eval {L : ℕ} {j : Fin L} (y : RingCoordinateKernel j) :
    y.val.val j = 0 := y.property

def ringCoordinateResidual {L : ℕ} (j : Fin L) (v : RingIncrements L) (hv : v.val j ≠ 0)
    (y : RingIncrements L) : RingCoordinateKernel j :=
  ⟨y-(y.val j/v.val j) • v,by
    change y.val j-(y.val j/v.val j)*v.val j = 0
    rw [div_mul_cancel₀ _ hv,sub_self]⟩

@[simp] theorem ringCoordinateResidual_val {L : ℕ} (j : Fin L) (v : RingIncrements L)
    (hv : v.val j ≠ 0) (y : RingIncrements L) :
    (ringCoordinateResidual j v hv y).val = y-(y.val j/v.val j) • v := rfl

def ringCoordinateSplit {L : ℕ} (j : Fin L) (v : RingIncrements L) (hv : v.val j ≠ 0)
    (a : ℝ) (ha : a ≠ 0) : RingIncrements L ≃L[ℝ] (ℝ × RingCoordinateKernel j) := by
  let E : RingIncrements L ≃ₗ[ℝ] (ℝ × RingCoordinateKernel j) :=
  { toFun := fun y ↦ (a*y.val j,ringCoordinateResidual j v hv y)
    invFun := fun p ↦ p.2.val+(p.1/(a*v.val j)) • v
    left_inv := by
      intro y
      change (ringCoordinateResidual j v hv y).val+(a*y.val j/(a*v.val j)) • v = y
      rw [ringCoordinateResidual_val,show a*y.val j/(a*v.val j) = y.val j/v.val j by
        field_simp [ha,hv],sub_add_cancel]
    right_inv := by
      intro p
      have hEval : (p.2.val+(p.1/(a*v.val j)) • v).val j = p.1/a := by
        change p.2.val.val j+(p.1/(a*v.val j))*v.val j = _
        rw [ringCoordinateKernel_eval]
        field_simp [ha,hv]
        ring
      apply Prod.ext
      · change a*(p.2.val+(p.1/(a*v.val j)) • v).val j = p.1
        rw [hEval,mul_comm,div_mul_cancel₀ _ ha]
      · apply Subtype.ext
        change (ringCoordinateResidual j v hv (p.2.val+(p.1/(a*v.val j)) • v)).val = p.2.val
        rw [ringCoordinateResidual_val,hEval,show p.1/a/v.val j = p.1/(a*v.val j) by ring,add_sub_cancel_right]
    map_add' := by
      intro y z
      apply Prod.ext
      · change a*(y.val j+z.val j) = a*y.val j+a*z.val j
        ring
      · apply Subtype.ext
        change (ringCoordinateResidual j v hv (y+z)).val =
          (ringCoordinateResidual j v hv y).val+(ringCoordinateResidual j v hv z).val
        simp only [ringCoordinateResidual_val]
        have h : (y+z).val j = y.val j+z.val j := rfl
        rw [h,add_div,add_smul]
        abel
    map_smul' := by
      intro c y
      apply Prod.ext
      · change a*(c*y.val j) = c*(a*y.val j)
        ring
      · apply Subtype.ext
        change (ringCoordinateResidual j v hv (c • y)).val = c • (ringCoordinateResidual j v hv y).val
        simp only [ringCoordinateResidual_val]
        have h : (c • y).val j = c*y.val j := rfl
        rw [h,smul_sub,smul_smul,mul_div_assoc] }
  have hEval : Continuous (fun y : RingIncrements L ↦ y.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hRes : Continuous (ringCoordinateResidual j v hv) := by
    exact (continuous_id.sub ((hEval.div_const _).smul continuous_const)).subtype_mk _
  exact { E with
    continuous_toFun := (hEval.const_mul a).prodMk hRes
    continuous_invFun := (continuous_subtype_val.comp continuous_snd).add
      ((continuous_fst.div_const _).smul continuous_const) }

@[simp] theorem ringCoordinateSplit_fst {L : ℕ} (j : Fin L) (v : RingIncrements L)
    (hv : v.val j ≠ 0) (a : ℝ) (ha : a ≠ 0) (y : RingIncrements L) :
    (ringCoordinateSplit j v hv a ha y).1 = a*y.val j := rfl

@[simp] theorem ringCoordinateSplit_snd {L : ℕ} (j : Fin L) (v : RingIncrements L)
    (hv : v.val j ≠ 0) (a : ℝ) (ha : a ≠ 0) (y : RingIncrements L) :
    (ringCoordinateSplit j v hv a ha y).2 = ringCoordinateResidual j v hv y := rfl

theorem ringCoordinateSplit_symm_apply {L : ℕ} (j : Fin L) (v : RingIncrements L)
    (hv : v.val j ≠ 0) (a : ℝ) (ha : a ≠ 0) (p : ℝ × RingCoordinateKernel j) :
    (ringCoordinateSplit j v hv a ha).symm p = p.2.val+(p.1/(a*v.val j)) • v := rfl

set_option backward.isDefEq.respectTransparency false in
theorem exists_map_ringCoordinateSplit_pinnedIncrementMeasure (k : ℕ) (j : Fin (k+1))
    (v : RingIncrements (k+1)) (hv : v.val j ≠ 0) (a : ℝ) (ha : a ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (pinnedIncrementMeasure k).map (ringCoordinateSplit j v hv a ha) =
        c • ((volume : Measure ℝ).prod (addHaar : Measure (RingCoordinateKernel j))) := by
  let T := ringCoordinateSplit j v hv a ha
  let μ := (pinnedIncrementMeasure k).map T
  let ν := (volume : Measure ℝ).prod (addHaar : Measure (RingCoordinateKernel j))
  let _ : IsAddHaarMeasure μ := by
    change IsAddHaarMeasure ((pinnedIncrementMeasure k).map T)
    have h := ContinuousAddEquiv.isAddHaarMeasure_map (pinnedIncrementMeasure k)
      (G := RingIncrements (k+1)) (H := ℝ × RingCoordinateKernel j)
      { toFun := T
        invFun := T.symm
        left_inv := T.left_inv
        right_inv := T.right_inv
        map_add' := fun x y ↦ T.map_add x y
        continuous_toFun := T.continuous
        continuous_invFun := T.symm.continuous }
    exact h
  let _ : IsAddHaarMeasure ν := Measure.prod.instIsAddHaarMeasure
    (volume : Measure ℝ) (addHaar : Measure (RingCoordinateKernel j))
  refine ⟨addHaarScalarFactor μ ν,?_,ENNReal.coe_ne_top,isAddLeftInvariant_eq_smul μ ν⟩
  simpa only [ne_eq,ENNReal.coe_eq_zero] using (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'

end NHBandPoisson
