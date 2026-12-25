module

public import NHBandPoisson.PoissonDirectionRefresh
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Section 6.2. Conditioning on all rows outside a fixed block is the
same as replacing that block by the corresponding rows of a fresh
sample. This statement applies to any nonnegative measurable test. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace NHBandPoisson

variable {W L : ℕ}

/-- Erase the selected block of rows and retain all other entries. -/
def directionExterior (a : Fin L) (X : BandMatrix W L) : BandMatrix W L :=
  directionRefresh a (X,0)

/-- The σ-algebra of the rows outside block a. -/
@[instance_reducible] def directionExteriorRows (W : ℕ) (a : Fin L) : MeasurableSpace (BandMatrix W L) :=
  MeasurableSpace.comap (directionExterior a) inferInstance

theorem directionExteriorRows_le (W : ℕ) (a : Fin L) :
    directionExteriorRows W a ≤ (inferInstance : MeasurableSpace (BandMatrix W L)) := by
  exact measurable_iff_comap_le.mp (show Measurable (directionExterior (W:=W) a) from
    (measurable_directionRefresh a).comp (measurable_id.prodMk measurable_const))

theorem directionExterior_refresh (a : Fin L) (X Y : BandMatrix W L) :
    directionExterior a (directionRefresh a (X,Y)) = directionExterior a X := by
  ext i j
  by_cases hi : i.1=a <;> simp [directionExterior,directionRefresh,hi]

theorem directionRefresh_exterior (a : Fin L) (X Y : BandMatrix W L) :
    directionRefresh a (directionExterior a X,Y) = directionRefresh a (X,Y) := by
  ext i j
  by_cases hi : i.1=a <;> simp [directionExterior,directionRefresh,hi]

theorem directionExteriorRows_mem_refresh {a : Fin L} {S : Set (BandMatrix W L)}
    (hs : MeasurableSet[directionExteriorRows W a] S) (X Y : BandMatrix W L) :
    directionRefresh a (X,Y) ∈ S ↔ X ∈ S := by
  obtain ⟨T,_,rfl⟩ := hs
  simp only [mem_preimage,directionExterior_refresh]

/-- Exterior measurability is equivalent to ordinary measurability and
invariance under every replacement of the chosen block of rows. -/
theorem measurable_directionExteriorRows_iff {a : Fin L} {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {A : BandMatrix W L → E} :
    Measurable[directionExteriorRows W a] A ↔
      Measurable A ∧ ∀ X Y, A (directionRefresh a (X,Y)) = A X := by
  constructor
  · intro hA
    refine ⟨hA.mono (directionExteriorRows_le _ _) le_rfl,fun X Y ↦ ?_⟩
    exact (directionExteriorRows_mem_refresh (hA (measurableSet_singleton (A X))) X Y).mpr
      (mem_singleton _)
  · rintro ⟨hA,h⟩
    have hEq : A ∘ directionExterior a = A := funext fun X ↦ h X 0
    exact hEq ▸ (show Measurable[directionExteriorRows W a] (A ∘ directionExterior a) from
      hA.comp (measurable_iff_comap_le.mpr le_rfl))

theorem direction_conditional_refresh {μ : Measure (BandMatrix W L)} [IsProbabilityMeasure μ]
    (a : Fin L) (hr : MeasurePreserving (directionRefresh a) (μ.prod μ) μ)
    {F : BandMatrix W L → ℝ≥0∞} (hF : Measurable F) :
    μ⁻[F | directionExteriorRows W a] =ᵐ[μ] fun X ↦ ∫⁻ Y, F (directionRefresh a (X,Y)) ∂μ := by
  let G (X : BandMatrix W L) := ∫⁻ Y, F (directionRefresh a (X,Y)) ∂μ
  have hG : Measurable[directionExteriorRows W a] G := by
    apply measurable_directionExteriorRows_iff.mpr
    refine ⟨(hF.comp hr.measurable).lintegral_prod_right',fun X Y ↦ ?_⟩
    have he (Z : BandMatrix W L) :
        directionRefresh a (directionRefresh a (X,Y),Z) = directionRefresh a (X,Z) := by
      rw [← directionRefresh_exterior,directionExterior_refresh,directionRefresh_exterior]
    simp only [G,he]
  refine (ae_eq_condLExp (directionExteriorRows_le W a) μ F hG ?_).symm
  intro S hS
  have hS' := directionExteriorRows_le W a S hS
  have hm := hF.indicator hS'
  rw [← lintegral_indicator hS',← lintegral_indicator hS',← hr.lintegral_comp hm,
    lintegral_prod (fun p ↦ S.indicator F (directionRefresh a p)) (hm.comp hr.measurable).aemeasurable]
  apply lintegral_congr
  intro X
  by_cases hx : X ∈ S
  · have hy (Y) := (directionExteriorRows_mem_refresh hS X Y).mpr hx
    simp only [indicator_of_mem hx,indicator_of_mem (hy _),G]
  · have hy (Y) : directionRefresh a (X,Y) ∉ S :=
      mt (directionExteriorRows_mem_refresh hS X Y).mp hx
    simp only [indicator_of_notMem hx,indicator_of_notMem (hy _),lintegral_zero]

end NHBandPoisson
