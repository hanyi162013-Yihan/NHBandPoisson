module

public import NHBandPoisson.CrossoverRankOneAngularWindingIntegral
public import NHBandPoisson.CrossoverRankOneChartFrames

/-! The rank-one Haar frame integral of a phase-invariant test
is a winding integral in the principal free coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "T" => (2*Real.pi)
local notation "A" => AddCircle T
local instance : Fact (0<T) := ⟨by positivity⟩

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary (Fin 1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ

private theorem map_cyclicPrefixValues {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (y : J → G) (i : J) :
    f (cyclicPrefixValues y i)=cyclicPrefixValues (f ∘ y) i := by
  unfold cyclicPrefixValues
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem ginibreRankOneUnitaryAngle_coe_real (x : ℝ) :
    ginibreRankOneUnitaryAngle (x:A)=crossoverRankOneCircleUnitary (Circle.exp x) := by
  unfold ginibreRankOneUnitaryAngle
  rw [Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,
    div_self (by positivity : T≠0),one_mul]
  apply Subtype.ext
  ext i j
  have hij : j=i := Subsingleton.elim _ _
  subst j
  change (Circle.exp x:ℂ)=crossoverRankOneScalarMatrix (Circle.exp x:ℂ) i i
  simp [crossoverRankOneScalarMatrix]

theorem crossoverRankOneAngularFrame_eq_unitaryAngle (y : J → ℝ) (i : J) :
    crossoverRankOneAngularFrame y i = ginibreRankOneUnitaryAngle ((cyclicPrefixValues y i:ℝ):A) := by
  rw [ginibreRankOneUnitaryAngle_coe_real]
  unfold crossoverRankOneAngularFrame
  rw [← map_cyclicPrefixValues]
  rfl

theorem continuous_crossoverRankOneAngularFrame :
    Continuous (crossoverRankOneAngularFrame (l:=l)) := by
  apply continuous_pi
  intro i
  have h (y : J → ℝ) : crossoverRankOneAngularFrame y i=
      ginibreRankOneUnitaryAngle ((cyclicPrefixValues y i:ℝ):A) :=
    crossoverRankOneAngularFrame_eq_unitaryAngle y i
  simp_rw [h,cyclicPrefixValues_eq_sum_prefixBonds]
  apply ginibreRankOneUnitaryAngle.continuous.comp
  apply (AddCircle.continuous_mk' T).comp
  exact continuous_finsetSum _ fun j _ ↦ continuous_apply j

theorem crossoverRankOneCircleCoordinates_angularFrame (a : A) (v : Fin l → A) (i : J) :
    ginibreRankOneUnitaryAngle ((crossoverRankOneCircleCoordinates (l:=l)).symm (a,v) i) =
      ginibreRankOneUnitaryAngle a*crossoverRankOneAngularFrame (crossoverRankOneClosedPrincipalAngles v) i := by
  let y := crossoverRankOneClosedPrincipalAngles v
  have hY : ((QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) ∘ y)=crossoverRankOneFreeCircleArray v := by
    funext j
    exact coe_crossoverRankOnePrincipalAngle _
  have hC : ((cyclicPrefixValues y i:ℝ):A)=cyclicPrefixValues (crossoverRankOneFreeCircleArray v) i := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples T)) (cyclicPrefixValues y i)=_
    rw [map_cyclicPrefixValues,hY]
  change ginibreRankOneUnitaryAngle (a+cyclicPrefixValues (crossoverRankOneFreeCircleArray v) i)=_
  rw [ginibreRankOneUnitaryAngle_add,crossoverRankOneAngularFrame_eq_unitaryAngle,hC]

set_option maxHeartbeats 1800000 in
theorem integral_crossoverRankOneHaarFrame_eq_free (F : (J → U) → ℂ)
    (hF : ∀ (a : U) (y : J → U), F (fun i ↦ a*y i)=F y) :
    (∫ y : J → U, F y ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin 1))) =
      ∫ v : Fin l → A, F (crossoverRankOneAngularFrame (crossoverRankOneClosedPrincipalAngles v))
        ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle) := by
  let H : Measure A := AddCircle.haarAddCircle
  let μ := Measure.pi (fun _ : J ↦ H)
  let ν := Measure.pi (fun _ : Fin l ↦ H)
  let π := Measure.pi (fun _ : J ↦ complexUnitaryHaar (Fin 1))
  let e := MeasurableEquiv.piCongrRight (fun _ : J ↦ ginibreRankOneUnitaryAngle.toMeasurableEquiv)
  let p : (J → A) ≃ᵐ (A × (Fin l → A)) :=
    { toEquiv := (crossoverRankOneCircleCoordinates (l:=l)).toEquiv
      measurable_toFun := continuous_crossoverRankOneCircleCoordinates.measurable
      measurable_invFun := continuous_crossoverRankOneCircleCoordinates_symm.measurable }
  have he : MeasurePreserving e μ π :=
    measurePreserving_pi (fun _ : J ↦ H) (fun _ ↦ complexUnitaryHaar (Fin 1))
      (fun _ ↦ measurePreserving_ginibreRankOneUnitaryAngle)
  have hp : MeasurePreserving p μ (H.prod ν) := measurePreserving_crossoverRankOneCircleCoordinates
  rw [← he.integral_comp',← (hp.symm p).integral_comp']
  let f (v : Fin l → A) := F (crossoverRankOneAngularFrame (crossoverRankOneClosedPrincipalAngles v))
  have hEq (z : A × (Fin l → A)) : F (e (p.symm z))=f z.2 := by
    have heq : e (p.symm z)=fun i ↦ ginibreRankOneUnitaryAngle z.1*
        crossoverRankOneAngularFrame (crossoverRankOneClosedPrincipalAngles z.2) i :=
      funext (crossoverRankOneCircleCoordinates_angularFrame z.1 z.2)
    rw [heq,hF]
  calc
    _ = ∫ z, f z.2 ∂H.prod ν := integral_congr_ae (ae_of_all _ hEq)
    _ = _ := by rw [integral_fun_snd f,probReal_univ,one_smul]

set_option maxHeartbeats 2200000 in
theorem integral_crossoverRankOneHaarFrame_eq_windings (F : (J → U) → ℂ)
    (hInv : ∀ (a : U) (y : J → U), F (fun i ↦ a*y i)=F y)
    (hI : Integrable F (Measure.pi (fun _ : J ↦ complexUnitaryHaar (Fin 1))))
    (hF : Measurable F) :
    (∫ y : J → U, F y ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin 1))) =
      ((2*Real.pi)⁻¹)^l *
        ∑ m ∈ crossoverRankOneAdmissibleWindings (l+1),
          ∫ z in crossoverRankOneOpenWindingChart m,
            F (crossoverRankOneAngularFrame (crossoverRankOneRealWindingArray m z)) := by
  let H : Measure A := AddCircle.haarAddCircle
  let μ := Measure.pi (fun _ : J ↦ H)
  let ν := Measure.pi (fun _ : Fin l ↦ H)
  let π := Measure.pi (fun _ : J ↦ complexUnitaryHaar (Fin 1))
  let c := ((ENNReal.ofReal T)⁻¹)^l
  let e := MeasurableEquiv.piCongrRight (fun _ : J ↦ ginibreRankOneUnitaryAngle.toMeasurableEquiv)
  let p : (J → A) ≃ᵐ (A × (Fin l → A)) :=
    { toEquiv := (crossoverRankOneCircleCoordinates (l:=l)).toEquiv
      measurable_toFun := continuous_crossoverRankOneCircleCoordinates.measurable
      measurable_invFun := continuous_crossoverRankOneCircleCoordinates_symm.measurable }
  let G (z : J → ℝ) := F (crossoverRankOneAngularFrame z)
  let W := crossoverRankOneAdmissibleWindings (l+1)
  let S (m : ℤ) := ((volume : Measure (Fin l → ℝ)).restrict
    (crossoverRankOneOpenWindingChart m)).map (crossoverRankOneRealWindingArray m)
  have he : MeasurePreserving e μ π :=
    measurePreserving_pi (fun _ : J ↦ H) (fun _ ↦ complexUnitaryHaar (Fin 1))
      (fun _ ↦ measurePreserving_ginibreRankOneUnitaryAngle)
  have hp : MeasurePreserving p μ (H.prod ν) := measurePreserving_crossoverRankOneCircleCoordinates
  have hG : Measurable G := hF.comp continuous_crossoverRankOneAngularFrame.measurable
  have hEq (z : A × (Fin l → A)) : F (e (p.symm z))=G (crossoverRankOneClosedPrincipalAngles z.2) := by
    have heq : e (p.symm z)=fun i ↦ ginibreRankOneUnitaryAngle z.1*
        crossoverRankOneAngularFrame (crossoverRankOneClosedPrincipalAngles z.2) i :=
      funext (crossoverRankOneCircleCoordinates_angularFrame z.1 z.2)
    rw [heq,hInv]
  have hJoint := (he.comp (hp.symm p)).integrable_comp_of_integrable hI
  have hFree : Integrable (G ∘ crossoverRankOneClosedPrincipalAngles (l:=l)) ν := by
    have hJ : Integrable (fun z : A × (Fin l → A) ↦ G (crossoverRankOneClosedPrincipalAngles z.2))
        (H.prod ν) := hJoint.congr (ae_of_all _ hEq)
    change Integrable (fun v : Fin l → A ↦ G (crossoverRankOneClosedPrincipalAngles v)) ν
    simpa only [integral_const,probReal_univ,one_smul] using hJ.integral_prod_right
  have hClosed := measurable_crossoverRankOneClosedPrincipalAngles (l:=l)
  have hMap : Integrable G (ν.map crossoverRankOneClosedPrincipalAngles) :=
    (integrable_map_measure hG.aestronglyMeasurable hClosed.aemeasurable).mpr hFree
  have hS : ν.map crossoverRankOneClosedPrincipalAngles=c • ∑ m ∈ W, S m :=
    map_crossoverRankOneClosedPrincipalAngles
  have hc₀ : c≠0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have hc₁ : c≠⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hInt : Integrable G (∑ m ∈ W, S m) :=
    (integrable_smul_measure hc₀ hc₁).mp (hS ▸ hMap)
  rw [integral_crossoverRankOneHaarFrame_eq_free F hInv]
  change (∫ v, G (crossoverRankOneClosedPrincipalAngles v) ∂ν)=_
  rw [← integral_map hClosed.aemeasurable hG.aestronglyMeasurable,hS,integral_smul_measure,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hInt)]
  simp_rw [S,integral_map (continuous_crossoverRankOneRealWindingArray _).measurable.aemeasurable hG.aestronglyMeasurable]
  simp only [c,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofReal (show 0≤T by positivity),
    Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv]
  rfl

end NHBandPoisson
