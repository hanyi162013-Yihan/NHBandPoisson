module

public import NHBandPoisson.MarkedPoissonAnchorBinomial

/-! Single marked windows have exact Poisson counts and mean
equal to their product intensity, including windows of zero intensity. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal symmDiff

namespace NHBandPoisson

theorem measureReal_nonzero_count_le_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {N : X → ℕ} (hN : Measurable N)
    (hInt : Integrable (fun x ↦ (N x : ℝ)) μ) :
    μ.real {x | N x ≠ 0} ≤ ∫ x, (N x : ℝ) ∂μ := by
  let E := {x | N x ≠ 0}
  have hE : MeasurableSet E := (measurableSet_eq_fun hN measurable_const).compl
  have hEmpty : E ∆ (∅ : Set X) = E := by ext x; simp [Set.mem_symmDiff]
  have hP : ∀ x ∈ E ∆ (∅ : Set X), 0 < N x := by
    intro x hx
    have he : x ∈ E := by simpa only [hEmpty] using hx
    exact Nat.pos_of_ne_zero he
  simpa only [hEmpty] using measureReal_symmDiff_le_integral_of_count μ hE MeasurableSet.empty hInt hP

theorem markedPairIntensity_ne_top_of_spectralBound {B : Set ℂ} {D : Set (ℂ × ℝ)}
    (hBb : Bornology.IsBounded B) (hSub : D ⊆ B ×ˢ univ) :
    markedPairIntensity D ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono hSub)
  rw [markedPairIntensity, Measure.prod_prod, measure_univ, mul_one]
  exact ne_top_of_le_ne_top hBb.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)

namespace MarkedPoissonSample

def orientedPairCount (b : Bool) (D : Set (ℂ × ℝ)) (x : State) : ℕ :=
  markedVagueCount ({b} ×ˢ D) (configuration x)

theorem measurable_orientedPairCount (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) :
    Measurable (orientedPairCount b D) :=
  (measurable_markedVagueCount ((measurableSet_singleton _).prod hD)).comp continuous_configuration.measurable

theorem map_law_orientedPairCount_eq_poisson (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hSub : D ⊆ B ×ˢ univ) :
    law.map (orientedPairCount b D) = poissonMeasure (markedPairIntensity D).toNNReal := by
  let V (x : State) (_ : Unit) := orientedPairCount b D x
  have hV : Measurable V := Measurable.of_eval fun _ ↦ measurable_orientedPairCount b hD
  have h := orientedPairCountVectorLaw_eq_product (I := Unit) (fun _ ↦ b) (D := fun _ ↦ D)
    (fun _ ↦ hD) hB hBb (fun _ ↦ hSub) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
  change law.map V = _ at h
  change law.map ((fun k : Unit → ℕ ↦ k ()) ∘ V) = _
  rw [← Measure.map_map (measurable_pi_apply ()) hV, h, Measure.pi_map_eval]
  simp

theorem integral_orientedPairCount_eq_intensity (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hSub : D ⊆ B ×ˢ univ) :
    Integrable (fun x ↦ (orientedPairCount b D x : ℝ)) law ∧
      (∫ x, (orientedPairCount b D x : ℝ) ∂law) = markedPairIntensity.real D := by
  let F := orientedPairCount b D
  have hF : Measurable F := measurable_orientedPairCount b hD
  have hE : Measurable (fun x ↦ (F x : ℝ≥0∞)) := (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp hF
  have hFinite := markedPairIntensity_ne_top_of_spectralBound hBb hSub
  have hMean : (∫⁻ x, (F x : ℝ≥0∞) ∂law) = markedPairIntensity D := by
    rw [← lintegral_map (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞))) hF]
    change (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂law.map (orientedPairCount b D)) = _
    rw [map_law_orientedPairCount_eq_poisson b hD hB hBb hSub, lintegral_natCast_poissonMeasure,
      ENNReal.coe_toNNReal hFinite]
  constructor
  · simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hE.aemeasurable (hMean ▸ hFinite)
  · have hLt : ∀ᵐ x ∂law, (F x : ℝ≥0∞) < ∞ := ae_of_all _ fun _ ↦ ENNReal.natCast_lt_top _
    simpa only [ENNReal.toReal_natCast, hMean, measureReal_def] using integral_toReal hE.aemeasurable hLt

theorem orientedPairCount_natCast_eq_atoms (x : State) (b : Bool)
    {D : Set (ℂ × ℝ)} (hD : MeasurableSet D) {B : Set ℂ} (hBb : Bornology.IsBounded B)
    (hSub : D ⊆ B ×ˢ univ) :
    (orientedPairCount b D x : ℝ≥0∞) = atoms x ({b} ×ˢ D) :=
  markedVagueCount_natCast_eq_atoms_of_spectralBound x ((measurableSet_singleton _).prod hD)
    hBb (fun _ hp ↦ (hSub hp.2).1)

theorem ae_atoms_orientedPairWindow_null (b : Bool) {D : Set (ℂ × ℝ)} (hD : MeasurableSet D)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hSub : D ⊆ B ×ˢ univ)
    (hNull : markedPairIntensity D = 0) :
    ∀ᵐ x ∂law, atoms x ({b} ×ˢ D) = 0 := by
  obtain ⟨hI, hMean⟩ := integral_orientedPairCount_eq_intensity b hD hB hBb hSub
  have h := measureReal_nonzero_count_le_integral law (measurable_orientedPairCount b hD) hI
  have hZeroR : markedPairIntensity.real D = 0 := by rw [measureReal_def, hNull, ENNReal.toReal_zero]
  rw [hMean, hZeroR] at h
  have hZero : law {x | orientedPairCount b D x ≠ 0} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)
  have he : {x : State | atoms x ({b} ×ˢ D) ≠ 0} = {x | orientedPairCount b D x ≠ 0} := by
    ext x
    change ((atoms x) ({b} ×ˢ D) ≠ 0) ↔ orientedPairCount b D x ≠ 0
    rw [← orientedPairCount_natCast_eq_atoms x b hD hBb hSub]
    simp
  rw [ae_iff, he]
  exact hZero

end MarkedPoissonSample

end NHBandPoisson
