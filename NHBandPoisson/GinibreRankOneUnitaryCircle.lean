module

public import NHBandPoisson.UnitaryHaarSymmetries
public import NHBandPoisson.GinibreCircleHeatBounds
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! In rank one the matrix group is the unit circle. The additive
angle coordinate carries probability Haar measure to probability Haar measure. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

local notation "U" => ComplexUnitary (Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "A" => AddCircle (2*Real.pi)

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem norm_ginibreRankOneUnitary_entry (u : U) : ‖u.val 0 0‖=1 := by
  let z := u.val 0 0
  have h : star z*z=1 := by
    have he := congrArg (fun B : M ↦ B 0 0) (complexUnitary_conjTranspose_mul u)
    simpa only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Matrix.one_apply_eq] using he
  have hN := congrArg norm h
  simp only [norm_mul,norm_star,norm_one] at hN
  nlinarith only [hN,norm_nonneg z]

def ginibreRankOneUnitaryCircle : U ≃* Circle where
  toFun u := ⟨u.val 0 0,mem_sphere_zero_iff_norm.mpr (norm_ginibreRankOneUnitary_entry u)⟩
  invFun z := ⟨fun _ _ ↦ (z:ℂ),Matrix.mem_unitaryGroup_iff'.mpr (by
    let B : M := fun _ _ ↦ (z:ℂ)
    change Bᴴ*B=(1:M)
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply]
    have h : i=j := Subsingleton.elim _ _
    rw [Matrix.one_apply,ite_eq_left h]
    change star (z:ℂ)*(z:ℂ)=1
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Circle.norm_coe]
    norm_num)⟩
  left_inv u := by
    apply Subtype.ext
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i j
    rfl
  right_inv z := rfl
  map_mul' u v := by
    apply Subtype.ext
    change (u.val*v.val) 0 0=u.val 0 0*v.val 0 0
    rw [Matrix.mul_apply,Fin.sum_univ_one]

theorem continuous_ginibreRankOneUnitaryCircle : Continuous ginibreRankOneUnitaryCircle := by
  apply Continuous.subtype_mk
  change Continuous (fun u : U ↦ u.val 0 0)
  exact (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)

theorem continuous_ginibreRankOneUnitaryCircle_symm : Continuous ginibreRankOneUnitaryCircle.symm := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Circle ↦ (fun _ _ ↦ (z:ℂ)) : Circle → M)
  exact continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtype_val

def ginibreRankOneUnitaryAngle : A ≃ₜ U :=
  (AddCircle.homeomorphCircle (show 2*Real.pi≠0 by positivity)).trans
    { toEquiv := ginibreRankOneUnitaryCircle.symm.toEquiv
      continuous_toFun := continuous_ginibreRankOneUnitaryCircle_symm
      continuous_invFun := continuous_ginibreRankOneUnitaryCircle }

theorem ginibreRankOneUnitaryAngle_zero : ginibreRankOneUnitaryAngle 0=1 := by
  unfold ginibreRankOneUnitaryAngle
  rw [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero]
  exact map_one ginibreRankOneUnitaryCircle.symm

theorem ginibreRankOneUnitaryAngle_add (a b : A) :
    ginibreRankOneUnitaryAngle (a+b)=ginibreRankOneUnitaryAngle a*ginibreRankOneUnitaryAngle b := by
  unfold ginibreRankOneUnitaryAngle
  simp only [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  exact map_mul ginibreRankOneUnitaryCircle.symm _ _

theorem ginibreRankOneUnitaryAngle_neg (a : A) :
    ginibreRankOneUnitaryAngle (-a)=(ginibreRankOneUnitaryAngle a)⁻¹ := by
  unfold ginibreRankOneUnitaryAngle
  simp only [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_neg]
  exact map_inv ginibreRankOneUnitaryCircle.symm _

theorem measurePreserving_ginibreRankOneUnitaryAngle :
    MeasurePreserving ginibreRankOneUnitaryAngle AddCircle.haarAddCircle (complexUnitaryHaar (Fin 1)) := by
  let m : Measure U := Measure.map ginibreRankOneUnitaryAngle AddCircle.haarAddCircle
  have hm := ginibreRankOneUnitaryAngle.continuous.measurable
  have : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsMulLeftInvariant m := by
    constructor
    intro u
    let a := ginibreRankOneUnitaryAngle.symm u
    have ha : ginibreRankOneUnitaryAngle a=u := ginibreRankOneUnitaryAngle.apply_symm_apply u
    unfold m
    have hu : Measurable (fun v : U ↦ u*v) := measurable_const.mul measurable_id
    rw [Measure.map_map hu hm]
    have he : ((u * ·) ∘ ginibreRankOneUnitaryAngle) = ginibreRankOneUnitaryAngle ∘ (a + ·) := by
      funext x
      change u*ginibreRankOneUnitaryAngle x=ginibreRankOneUnitaryAngle (a+x)
      rw [ginibreRankOneUnitaryAngle_add,ha]
    have ha' : Measurable (fun x : A ↦ a+x) := measurable_const_add a
    rw [he,← Measure.map_map hm ha',map_add_left_eq_self]
  refine ⟨hm,?_⟩
  change m=complexUnitaryHaar _
  exact eq_probabilityMeasure_of_left_right_invariance m _

end NHBandPoisson
