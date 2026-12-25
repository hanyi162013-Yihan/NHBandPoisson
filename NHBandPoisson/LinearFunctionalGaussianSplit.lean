module

public import NHBandPoisson.QuadraticRingCoordinateProduct

/-! Split a continuous linear observation from the hyperplane on
which it vanishes, using its inverse-Hessian direction. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

section Linear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def linearFunctionalResidual (F : X →L[ℝ] ℝ) (v : X) (hv : F v ≠ 0)
    (y : X) : ↥F.ker :=
  ⟨y-(F y/F v) • v,by
    change F (y-(F y/F v) • v) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]⟩

def linearFunctionalSplit (F : X →L[ℝ] ℝ) (v : X) (hv : F v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) : X ≃L[ℝ] (ℝ × ↥F.ker) := by
  let E : X ≃ₗ[ℝ] (ℝ × ↥F.ker) :=
  { toFun := fun y ↦ (a*F y,linearFunctionalResidual F v hv y)
    invFun := fun p ↦ p.2.val+(p.1/(a*F v)) • v
    left_inv := by
      intro y
      change y-(F y/F v) • v+(a*F y/(a*F v)) • v = y
      rw [show a*F y/(a*F v) = F y/F v by field_simp [ha,hv],sub_add_cancel]
    right_inv := by
      intro p
      have hB : F p.2.val = 0 := p.2.property
      have hF : F (p.2.val+(p.1/(a*F v)) • v) = p.1/a := by
        rw [map_add,map_smul,hB,zero_add,smul_eq_mul]
        field_simp [ha,hv]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change a*F (p.2.val+(p.1/(a*F v)) • v) = p.1
        rw [hF,mul_comm,div_mul_cancel₀ _ ha]
      · change p.2.val+(p.1/(a*F v)) • v-(F (p.2.val+(p.1/(a*F v)) • v)/F v) • v = p.2.val
        rw [hF,div_div,add_sub_cancel_right]
    map_add' := by
      intro y z
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change a*F (y+z) = a*F y+a*F z
        rw [map_add,mul_add]
      · change y+z-(F (y+z)/F v) • v = y-(F y/F v) • v+(z-(F z/F v) • v)
        rw [map_add,add_div,add_smul]
        abel
    map_smul' := by
      intro c y
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change a*F (c • y) = c*(a*F y)
        rw [map_smul,smul_eq_mul,mul_left_comm]
      · change c • y-(F (c • y)/F v) • v = c • (y-(F y/F v) • v)
        rw [map_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul] }
  have hRes : Continuous (linearFunctionalResidual F v hv) :=
    (continuous_id.sub ((F.continuous.div_const _).smul continuous_const)).subtype_mk _
  exact { E with
    continuous_toFun := (F.continuous.const_mul a).prodMk hRes
    continuous_invFun := (continuous_subtype_val.comp continuous_snd).add
      ((continuous_fst.div_const _).smul continuous_const) }

@[simp] theorem linearFunctionalSplit_fst (F : X →L[ℝ] ℝ) (v : X) (hv : F v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) (y : X) : (linearFunctionalSplit F v hv a ha y).1 = a*F y := rfl

@[simp] theorem linearFunctionalSplit_snd (F : X →L[ℝ] ℝ) (v : X) (hv : F v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) (y : X) :
    (linearFunctionalSplit F v hv a ha y).2.val = y-(F y/F v) • v := rfl

theorem linearFunctionalSplit_symm_apply (F : X →L[ℝ] ℝ) (v : X) (hv : F v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) (p : ℝ × ↥F.ker) :
    (linearFunctionalSplit F v hv a ha).symm p = p.2.val+(p.1/(a*F v)) • v := rfl

end Linear

set_option backward.isDefEq.respectTransparency false in
theorem exists_map_linearFunctionalSplit_pinnedIncrementMeasure
    (k : ℕ) (F : RingIncrements (k+1) →L[ℝ] ℝ) (v : RingIncrements (k+1)) (hv : F v ≠ 0)
    (a : ℝ) (ha : a ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (pinnedIncrementMeasure k).map (linearFunctionalSplit F v hv a ha) =
        c • ((volume : Measure ℝ).prod (addHaar : Measure ↥F.ker)) := by
  let T := linearFunctionalSplit F v hv a ha
  let μ := (pinnedIncrementMeasure k).map T
  let ν := (volume : Measure ℝ).prod (addHaar : Measure ↥F.ker)
  let _ : IsAddHaarMeasure μ := ContinuousAddEquiv.isAddHaarMeasure_map (pinnedIncrementMeasure k)
    (G := RingIncrements (k+1)) (H := ℝ × ↥F.ker)
    { toFun := T
      invFun := T.symm
      left_inv := T.left_inv
      right_inv := T.right_inv
      map_add' := fun x y ↦ T.map_add x y
      continuous_toFun := T.continuous
      continuous_invFun := T.symm.continuous }
  let _ : IsAddHaarMeasure ν := Measure.prod.instIsAddHaarMeasure
    (volume : Measure ℝ) (addHaar : Measure ↥F.ker)
  refine ⟨addHaarScalarFactor μ ν,?_,ENNReal.coe_ne_top,isAddLeftInvariant_eq_smul μ ν⟩
  simpa only [ne_eq,ENNReal.coe_eq_zero] using (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'

theorem quadraticRingEnergy_linearFunctionalSplit_symm {q W : ℝ} (hW : 0 < W)
    {L : ℕ} (F : RingIncrements L →L[ℝ] ℝ) (v : RingIncrements L) (hV : F v ≠ 0)
    (hv : ∀ y : RingIncrements L, (∑ i, v.val i*flatScoreLinear q L y.val i) = F y)
    (p : ℝ × ↥F.ker) :
    let T := linearFunctionalSplit F v hV (Real.sqrt W) (Real.sqrt_pos.mpr hW).ne'
    W*quadraticRingEnergy q (T.symm p).val =
      W*quadraticRingEnergy q p.2.val.val+p.1^2/(2*F v) := by
  intro T
  rw [linearFunctionalSplit_symm_apply]
  let t := p.1/(Real.sqrt W*F v)
  have h := quadraticRingEnergy_add_smul q p.2.val.val v.val t
  have hP : F p.2.val = 0 := p.2.property
  rw [hv p.2.val,hP,mul_zero,add_zero] at h
  have hV' : quadraticRingEnergy q v.val = F v/2 := congrArg (fun x : ℝ ↦ x/2) (hv v)
  rw [hV'] at h
  have hEq : W*(t^2*(F v/2)) = p.1^2/(2*F v) := by
    unfold t
    rw [div_pow,mul_pow,Real.sq_sqrt hW.le]
    field_simp [hV,hW.ne']
  change W*quadraticRingEnergy q (p.2.val.val+t • v.val) = _
  linarith only [congrArg (W*·) h,hEq]

end NHBandPoisson
