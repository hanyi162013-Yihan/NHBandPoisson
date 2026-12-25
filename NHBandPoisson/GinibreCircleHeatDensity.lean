module

public import NHBandPoisson.GinibreCircleHeatLaw
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-! Positive periodization on the additive circle intertwines the
density of a real step with its pushforward to the circle. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {T : ℝ}

def ginibreCirclePeriodization (T : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' g : AddSubgroup.zmultiples T, f (x+(g:ℝ))

theorem ginibreCirclePeriodization_add_lattice (f : ℝ → ℝ≥0∞) (x : ℝ)
    (g : AddSubgroup.zmultiples T) :
    ginibreCirclePeriodization T f (x+(g:ℝ)) = ginibreCirclePeriodization T f x := by
  unfold ginibreCirclePeriodization
  refine (tsum_congr fun h ↦ ?_).trans
    ((Equiv.addLeft g).tsum_eq (fun h : AddSubgroup.zmultiples T ↦ f (x+(h:ℝ))))
  change f ((x+(g:ℝ))+(h:ℝ))=f (x+((g:ℝ)+(h:ℝ)))
  rw [add_assoc]

theorem ginibreCirclePeriodization_eq_int_sum (hT : T ≠ 0) (f : ℝ → ℝ≥0∞) (x : ℝ) :
    ginibreCirclePeriodization T f x = ∑' n : ℤ, f (x+n•T) := by
  unfold ginibreCirclePeriodization
  calc
    _ = ∑' n : ℤ, f (x+((AddSubgroup.zmultiplesEquivInt hT).symm n : ℝ)) :=
      ((AddSubgroup.zmultiplesEquivInt hT).symm.toEquiv.tsum_eq
        (fun g : AddSubgroup.zmultiples T ↦ f (x+(g:ℝ)))).symm
    _ = _ := tsum_congr fun n ↦ by rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply]

variable [Fact (0 < T)]

def ginibreCircleProjectedDensity (f : ℝ → ℝ≥0∞) (x : AddCircle T) : ℝ≥0∞ :=
  ginibreCirclePeriodization T f ((AddCircle.measurableEquivIoc T 0 x).val)

theorem ginibreCircleProjectedDensity_coe (f : ℝ → ℝ≥0∞) (x : ℝ) :
    ginibreCircleProjectedDensity f (x : AddCircle T) = ginibreCirclePeriodization T f x := by
  let y := (AddCircle.measurableEquivIoc T 0 (x : AddCircle T)).val
  have hY : (y : AddCircle T)=(x : AddCircle T) := AddCircle.coe_equivIoc
  have h0 : ((y-x : ℝ) : AddCircle T)=0 := by rw [AddCircle.coe_sub,hY,sub_self]
  let g : AddSubgroup.zmultiples T := ⟨y-x,(QuotientAddGroup.eq_zero_iff (y-x)).mp h0⟩
  have he : y=x+(g:ℝ) := by unfold g; ring
  change ginibreCirclePeriodization T f y = _
  rw [he,ginibreCirclePeriodization_add_lattice]

theorem measurable_ginibreCircleProjectedDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (ginibreCircleProjectedDensity (T:=T) f) := by
  unfold ginibreCircleProjectedDensity ginibreCirclePeriodization
  apply Measurable.tsum
  intro g
  exact hf.comp (((measurable_subtype_coe : Measurable
    (Subtype.val : Ioc (0:ℝ) (0+T) → ℝ)).comp
      (AddCircle.measurableEquivIoc T 0).measurable).add measurable_const)

set_option maxHeartbeats 1900000 in
theorem map_ginibreCircle_withDensity (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (volume.withDensity f).map ((↑) : ℝ → AddCircle T) =
      (volume : Measure (AddCircle T)).withDensity (ginibreCircleProjectedDensity f) := by
  let π : ℝ → AddCircle T := (↑)
  have hπ : Measurable π := AddCircle.measurable_mk'
  let Γ := AddSubgroup.zmultiples T
  let B := Ioc (0:ℝ) (0+T)
  have hFund : IsAddFundamentalDomain Γ B (volume : Measure ℝ) :=
    isAddFundamentalDomain_Ioc Fact.out 0
  have hQ (a : Γ) (x : ℝ) : π (a +ᵥ x) = π x := by
    change (((a:ℝ)+x : ℝ) : AddCircle T)=_
    rw [AddCircle.coe_add,show ((a:ℝ):AddCircle T)=0 from
      (QuotientAddGroup.eq_zero_iff (a:ℝ)).mpr a.property,zero_add]
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg hπ]
  change (∫⁻ x, (g ∘ π) x ∂volume.withDensity f) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf (hg.comp hπ),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ginibreCircleProjectedDensity hf) hg]
  change (∫⁻ x : ℝ, f x*g (π x)) =
    ∫⁻ u : AddCircle T, ginibreCircleProjectedDensity f u*g u
  rw [← AddCircle.lintegral_preimage T 0]
  calc
    _ = ∑' a : Γ, ∫⁻ x in B, f (a +ᵥ x)*g (π (a +ᵥ x)) := hFund.lintegral_eq_tsum'' _
    _ = ∑' a : Γ, ∫⁻ x in B, f (x+(a:ℝ))*g (π x) := by
      apply tsum_congr
      intro a
      apply lintegral_congr
      intro x
      rw [hQ]
      change f ((a:ℝ)+x)*g (π x)=_
      rw [add_comm (a:ℝ) x]
    _ = ∫⁻ x in B, ∑' a : Γ, f (x+(a:ℝ))*g (π x) := by
      symm
      apply lintegral_tsum
      intro a
      exact ((hf.comp (measurable_id.add measurable_const)).mul (hg.comp hπ)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      change (∑' a : Γ, f (x+(a:ℝ))*g (π x))=ginibreCircleProjectedDensity f (π x)*g (π x)
      rw [show ginibreCircleProjectedDensity f (π x) = ginibreCirclePeriodization T f x from
        ginibreCircleProjectedDensity_coe f x,ginibreCirclePeriodization,ENNReal.tsum_mul_right]

theorem ginibreCircleHeatLaw_eq_density (t : ℝ≥0) (ht : t ≠ 0) :
    ginibreCircleHeatLaw T t =
      (volume : Measure (AddCircle T)).withDensity (ginibreCircleProjectedDensity (gaussianPDF 0 t)) := by
  rw [ginibreCircleHeatLaw,gaussianReal_of_var_ne_zero _ ht]
  exact map_ginibreCircle_withDensity (gaussianPDF 0 t) (measurable_gaussianPDF 0 t)

end NHBandPoisson
