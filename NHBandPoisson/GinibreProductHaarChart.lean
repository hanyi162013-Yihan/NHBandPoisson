module

public import NHBandPoisson.GinibreExponentialHaarRestrict
public import NHBandPoisson.GinibreCyclicHaarJacobian

/-! The exact product Haar chart in the flat cyclic coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem measurePreserving_withDensity_comp
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {e : X → Y} {μ : Measure X} {ν : Measure Y} (he : MeasurePreserving e μ ν)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    MeasurePreserving e (μ.withDensity (f ∘ e)) (ν.withDensity f) := by
  refine ⟨he.measurable,Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply he.measurable hs,withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs,← lintegral_indicator (he.measurable hs),← lintegral_indicator hs,
    ← he.map_eq,lintegral_map (hf.indicator hs) he.measurable]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s <;> simp [hx,Function.comp_def]

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "I" => (F × F)
local notation "V" => (I → ℝ)

def ginibreProductExponential {J : Type*} [Fintype J] (x : J × I → ℝ) : J → U :=
  fun i ↦ ginibreHermitianCoordinateExp (ginibreAngularCoordinateSlice k i x)

def ginibreProductExponentialBox {J : Type*} [Fintype J] (r : ℝ) : Set (J × I → ℝ) :=
  {x | ∀ i : J, ginibreAngularCoordinateSlice k i x ∈ Metric.ball 0 r}

def ginibreLocalProductExponentialDensity {J : Type*} [Fintype J] (r : ℝ) (x : J × I → ℝ) : ℝ≥0∞ :=
  ∏ i, ginibreLocalExponentialDensity r (ginibreAngularCoordinateSlice k i x)

theorem continuous_ginibreProductExponential {J : Type*} [Fintype J] :
    Continuous (@ginibreProductExponential k J _) := by
  apply continuous_pi
  intro i
  exact continuous_ginibreHermitianCoordinateExp.comp (ginibreAngularCoordinateSlice k i).continuous

theorem isOpen_ginibreProductExponentialBox {J : Type*} [Fintype J] (r : ℝ) :
    IsOpen (ginibreProductExponentialBox (k:=k) (J:=J) r) := by
  have h : ginibreProductExponentialBox (k:=k) (J:=J) r =
      ⋂ i : J, (ginibreAngularCoordinateSlice k i) ⁻¹' Metric.ball 0 r := by
    ext x
    simp [ginibreProductExponentialBox]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (ginibreAngularCoordinateSlice k i).continuous

private theorem ginibreProductExponential_injOn {J : Type*} [Fintype J] {r : ℝ}
    (h : InjOn (@ginibreHermitianCoordinateExp k) (Metric.ball 0 r)) :
    InjOn (@ginibreProductExponential k J _) (ginibreProductExponentialBox r) := by
  intro x hx y hy hxy
  funext p
  have hi := h (hx p.1) (hy p.1) (congrFun hxy p.1)
  exact congrFun hi p.2

theorem exists_ginibreProductExponential_haar (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ ∀ l : ℕ,
      let E := @ginibreProductExponential k₀ (Fin l) _
      let B := ginibreProductExponentialBox (k:=k₀) (J:=Fin l) r
      let ρ := ginibreLocalProductExponentialDensity (k:=k₀) (J:=Fin l) r
      let μ := Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k₀))
      InjOn E B ∧ Measurable ρ ∧ MeasurableSet (E '' B) ∧
        Measure.map E (volume.withDensity ρ)=μ.restrict (E '' B) := by
  obtain ⟨r,hr,hInj,hρ,hIm,hFin,hMap⟩ := exists_ginibreLocalExponentialDensity k₀
  refine ⟨r,hr,fun l ↦ ?_⟩
  let X := Fin k₀ × Fin k₀ → ℝ
  let Y := ComplexUnitary (Fin k₀)
  let e := MeasurableEquiv.curry (Fin l) (Fin k₀ × Fin k₀) ℝ
  let E₀ := @ginibreHermitianCoordinateExp k₀
  let E (x : Fin l → X) : Fin l → Y := fun i ↦ E₀ (x i)
  let v := @ginibreLocalExponentialDensity k₀ r
  let f (x : Fin l → X) := ∏ i, v (x i)
  let ν := (volume : Measure X).withDensity v
  let μ₀ := complexUnitaryHaar (Fin k₀)
  let A := E₀ '' Metric.ball 0 r
  have hE : Measurable E := measurable_pi_iff.mpr fun i ↦
    measurable_ginibreHermitianCoordinateExp.comp (measurable_pi_apply i)
  have hf : Measurable f := Finset.measurable_prod _ fun i _ ↦ hρ.comp (measurable_pi_apply i)
  have he : MeasurePreserving e volume volume :=
    (@volume_preserving_ginibreUncurry (Fin l) (Fin k₀ × Fin k₀) _ _).symm e.symm
  have heD := measurePreserving_withDensity_comp he hf
  have hImage : ginibreProductExponential (k:=k₀) ''
      ginibreProductExponentialBox (J:=Fin l) r = univ.pi (fun _ : Fin l ↦ A) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_univ_pi.mpr fun i ↦ ⟨_,hx i,rfl⟩
    · intro hz
      have hz' := mem_univ_pi.mp hz
      choose x hx hE₀ using hz'
      exact ⟨e.symm x,hx,funext hE₀⟩
  refine ⟨ginibreProductExponential_injOn hInj,hf.comp e.measurable,
    hImage ▸ MeasurableSet.univ_pi (fun _ ↦ hIm),?_⟩
  let : IsFiniteMeasure ν := hFin
  let : ∀ i : Fin l, SigmaFinite (((fun _ : Fin l ↦ ν) i).map E₀) :=
    fun _ ↦ IsFiniteMeasure.toSigmaFinite _
  change Measure.map (E ∘ e) (volume.withDensity (f ∘ e)) =
    (Measure.pi (fun _ : Fin l ↦ μ₀)).restrict
      (ginibreProductExponential (k:=k₀) '' ginibreProductExponentialBox r)
  have hVol : (volume : Measure (Fin l → X))=Measure.pi (fun _ : Fin l ↦ (volume : Measure X)) := rfl
  rw [← Measure.map_map hE e.measurable,heD.map_eq,hVol,
    ← pi_withDensity_eq_withDensity_fin _ _ (fun _ ↦ hρ)]
  change Measure.map E (Measure.pi (fun _ : Fin l ↦ ν)) = _
  rw [Measure.pi_map_pi (fun _ ↦ measurable_ginibreHermitianCoordinateExp.aemeasurable),
    hImage,Measure.restrict_pi_pi]
  exact congrArg Measure.pi (funext fun _ ↦ hMap)

end NHBandPoisson
