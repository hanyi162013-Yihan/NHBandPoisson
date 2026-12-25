module

public import NHBandPoisson.GinibreProductHaarChart

/-! Change of variables for functions on the product unitary chart. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "I" => (Fin k × Fin k)
local notation "V" => (Fin l × I → ℝ)
local notation "G" => (Fin l → ComplexUnitary (Fin k))

theorem ginibreLocalProductExponentialDensity_zero_of_not_mem {r : ℝ} (x : V)
    (hx : x ∉ ginibreProductExponentialBox (k:=k) (J:=Fin l) r) :
    ginibreLocalProductExponentialDensity (k:=k) r x=0 := by
  classical
  have hx' : ¬ ∀ i : Fin l, ginibreAngularCoordinateSlice k i x ∈ Metric.ball 0 r := hx
  obtain ⟨i,hi⟩ := not_forall.mp hx'
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Set.indicator_of_notMem hi _

private theorem ginibreProductExponential_restrict_map (r : ℝ)
    (hInj : InjOn (@ginibreProductExponential k (Fin l) _) (ginibreProductExponentialBox r))
    (hρ : Measurable (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r))
    (hMap : Measure.map ginibreProductExponential
        (volume.withDensity (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r)) =
      (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).restrict
        (ginibreProductExponential '' ginibreProductExponentialBox r))
    (s : Set V) (hs : MeasurableSet s) (hSub : s ⊆ ginibreProductExponentialBox r) :
    Measure.map ginibreProductExponential
        ((volume.withDensity (ginibreLocalProductExponentialDensity (k:=k) r)).restrict s) =
      (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).restrict
        (ginibreProductExponential '' s) := by
  let E := @ginibreProductExponential k (Fin l) _
  let B := ginibreProductExponentialBox (J:=Fin l) (k:=k) r
  let ρ := ginibreLocalProductExponentialDensity (J:=Fin l) (k:=k) r
  let μ := (volume : Measure V).withDensity ρ
  let ν := Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))
  have hE : Measurable E := continuous_ginibreProductExponential.measurable
  have hIm : MeasurableSet (E '' s) :=
    hs.image_of_continuousOn_injOn continuous_ginibreProductExponential.continuousOn (hInj.mono hSub)
  have hB : MeasurableSet B := (isOpen_ginibreProductExponentialBox r).measurableSet
  have hSupport : μ Bᶜ=0 := by
    rw [withDensity_apply _ hB.compl]
    have h : (∫⁻ x in Bᶜ, ρ x) = ∫⁻ _x in Bᶜ, (0:ℝ≥0∞) :=
      setLIntegral_congr_fun hB.compl fun x hx ↦ ginibreLocalProductExponentialDensity_zero_of_not_mem x hx
    rw [h,lintegral_zero]
  have hAE : ∀ᵐ x ∂μ, x ∈ B := ae_iff.mpr hSupport
  have hEq : E ⁻¹' (E '' s) =ᵐ[μ] s := by
    filter_upwards [hAE] with x hx
    change (E x ∈ E '' s) = (x ∈ s)
    apply propext
    constructor
    · rintro ⟨y,hy,he⟩
      rwa [← hInj (hSub hy) hx he]
    · exact fun hx' ↦ ⟨x,hx',rfl⟩
  change Measure.map E (μ.restrict s) = ν.restrict (E '' s)
  have hRestrict : (ν.restrict (E '' B)).restrict (E '' s) = ν.restrict (E '' s) := by
    rw [Measure.restrict_restrict hIm,Set.inter_eq_left.mpr (Set.image_mono hSub)]
  rw [← hRestrict,← hMap]
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hE ht,Measure.restrict_apply (hE ht),Measure.restrict_apply ht,
    Measure.map_apply hE (ht.inter hIm),Set.preimage_inter]
  apply measure_congr
  filter_upwards [hEq] with x hx
  change (x ∈ E ⁻¹' t ∩ s) = (x ∈ E ⁻¹' t ∩ E ⁻¹' (E '' s))
  simp only [Set.mem_inter_iff,hx]

theorem lintegral_ginibreProductHaarChart_image
    {r : ℝ} (hInj : InjOn (@ginibreProductExponential k (Fin l) _) (ginibreProductExponentialBox r))
    (hρ : Measurable (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r))
    (hMap : Measure.map ginibreProductExponential
        (volume.withDensity (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r)) =
      (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).restrict
        (ginibreProductExponential '' ginibreProductExponentialBox r))
    {s : Set V} (hs : MeasurableSet s) (hSub : s ⊆ ginibreProductExponentialBox r)
    (g : G → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u in ginibreProductExponential '' s, g u
      ∂Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))) =
        ∫⁻ x in s, ginibreLocalProductExponentialDensity r x*g (ginibreProductExponential x) := by
  rw [← ginibreProductExponential_restrict_map r hInj hρ hMap s hs hSub,
    lintegral_map hg continuous_ginibreProductExponential.measurable,
    restrict_withDensity hs]
  exact lintegral_withDensity_eq_lintegral_mul _ hρ (hg.comp continuous_ginibreProductExponential.measurable)

theorem lintegral_ginibreProductHaarChart_changeOfVariables {r : ℝ}
    (hInj : InjOn (@ginibreProductExponential k (Fin l) _) (ginibreProductExponentialBox r))
    (hρ : Measurable (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r))
    (hMap : Measure.map ginibreProductExponential
        (volume.withDensity (ginibreLocalProductExponentialDensity (k:=k) (J:=Fin l) r)) =
      (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).restrict
        (ginibreProductExponential '' ginibreProductExponentialBox r))
    {T : V → V} {s : Set V} (hs : MeasurableSet s)
    (hDiff : ∀ x ∈ s, DifferentiableAt ℝ T x) (hT : InjOn T s)
    (hSub : T '' s ⊆ ginibreProductExponentialBox r) (g : G → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ u in ginibreProductExponential '' (T '' s), g u
      ∂Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))) =
        ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ T x).det| *
          (ginibreLocalProductExponentialDensity r (T x) * g (ginibreProductExponential (T x))) := by
  have hD (x : V) (hx : x ∈ s) : HasFDerivWithinAt T (fderiv ℝ T x) s x :=
    (hDiff x hx).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_ginibreProductHaarChart_image hInj hρ hMap
    (measurable_image_of_fderivWithin hs hD hT) hSub g hg]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD hT _

end NHBandPoisson
