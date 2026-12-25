module

public import NHBandPoisson.CrossoverArcPhysicalCompanionLaw
public import NHBandPoisson.CrossoverArcCenterRegularReferenceMoments
public import NHBandPoisson.CrossoverArcPhysicalBackgroundWinding

/-! Moment bounds for the exact companion on the same innovation space
as the physical background likelihood. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

theorem measurePreserving_crossoverArcGaussianCompanionCoordinates {l : ℕ} (hl : 2≤l+1)
    {W : ℝ} (hW : 0<W) :
    let ν := crossoverGaussianBlockLaw (l+1)
    MeasurePreserving (crossoverArcGaussianCompanionCoordinates (l:=l) W) (ν.prod ν) (crossoverArcCenterTangentLaw l W) := by
  intro ν
  let T (x : Fin (l+1)→ℝ) : RingIncrements (l+1) :=
    ⟨crossoverRankOneScalarReference 0 W x,sum_crossoverRankOneScalarReference 0 W x⟩
  have hT : MeasurePreserving T ν (quadraticRingGaussianIncrementLaw 0 W l : Measure _) :=
    ⟨((continuous_crossoverRankOneScalarReference 0 W).subtype_mk (sum_crossoverRankOneScalarReference 0 W)).measurable,
      map_crossoverPinnedScalarReference_eq_quadraticRingGaussianIncrementLaw (q:=0) (δ:=1)
        le_rfl zero_lt_one le_rfl (by norm_num) hW hl⟩
  exact hT.prod (MeasurePreserving.id ν)

def crossoverArcCutGaussianCompanion {l : ℕ} (ρ : ℝ) (k : ℕ) (m : ℤ) (w : ℂ) (d : ℝ)
    (a : Fin (l+1)→ℂ) (x : Ω[l]) : ℂ :=
  (crossoverRankOneRegularChartReference ρ k 0 m).indicator (fun z ↦ (crossoverArcPhysicalCompanionPair k m w d a z).2) x

theorem crossoverArcCutGaussianCompanion_eq_regular {l : ℕ} (ρ : ℝ) (k : ℕ) (m : ℤ) (w : ℂ)
    (d : ℝ) (a : Fin (l+1)→ℂ) (x : Ω[l]) :
    crossoverArcCutGaussianCompanion ρ k m w d a x =
      crossoverArcCenterRegularReferenceValue ρ k (k+1) w d m a (crossoverArcGaussianCompanionCoordinates (k+1) x) := by
  have hMem : x∈crossoverRankOneRegularChartReference ρ k 0 m ↔
      crossoverArcGaussianCompanionCoordinates (k+1) x∈crossoverArcCenterRegularReferenceChart (k+1) m ρ := by
    simp only [crossoverRankOneRegularChartReference,
      crossoverArcCenterRegularReferenceChart,crossoverArcGaussianCompanionCoordinates,mem_ofPred_eq,norm_zero,
      zero_pow (by decide : (2:ℕ)≠0),Nat.cast_add_one]
  unfold crossoverArcCutGaussianCompanion crossoverArcCenterRegularReferenceValue
  by_cases h : x∈crossoverRankOneRegularChartReference ρ k 0 m
  · rw [indicator_of_mem h,indicator_of_mem (hMem.mp h)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (mt hMem.mpr h)]

theorem exists_eventually_integral_pow_crossoverArcCutGaussianCompanion_le
    (l k : ℕ→ℕ) (hl : ∀ j,3≤l j+1) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun j ↦ (l j+1:ℝ)/(k j+1)) atTop (𝓝 τ))
    (w : ℂ) (d : ℝ) (a : ∀ j,Fin (l j+1)→ℂ) {B : ℝ} (hB : 0≤B) (ha : ∀ j i,‖a j i‖≤B)
    {n : ℕ} (hn : 0<n) :
    ∃ r M : ℝ, 0<r ∧ 0<M ∧ ∀ ρ≤r, ∀ᶠ j in atTop, ∀ m : ℤ,
      let ν := crossoverGaussianBlockLaw (l j+1)
      let F := crossoverArcCutGaussianCompanion ρ (k j) m w d (a j)
      Integrable (fun z ↦ ‖F z‖^(n*2)) (ν.prod ν) ∧ (∫ z,‖F z‖^(n*2) ∂ν.prod ν)≤M := by
  obtain ⟨r,M,hr,hM,H⟩ := exists_eventually_integral_pow_crossoverArcCenterRegularReferenceValue_both_laws_le
    l k hl hk hRatio w d a hB ha hn
  refine ⟨r,M,hr,hM,?_⟩
  intro ρ hρ
  filter_upwards [H ρ hρ] with j hj m
  let W := (k j+1:ℝ)
  let U := crossoverArcCenterRegularReferenceValue ρ (k j) W w d m (a j)
  let T := crossoverArcGaussianCompanionCoordinates (l:=l j) W
  have hT := measurePreserving_crossoverArcGaussianCompanionCoordinates (show 2≤l j+1 by have := hl j; omega)
    (show 0<W by unfold W; positivity)
  have hm := ((measurable_crossoverArcCenterRegularReferenceValue (hl j) ρ (k j) W w d m (a j)).norm.pow_const (n*2)).aestronglyMeasurable
    (μ:=crossoverArcCenterTangentLaw (l j) W)
  obtain ⟨hI,hub⟩ := (hj m).2
  simp_rw [crossoverArcCutGaussianCompanion_eq_regular]
  let ν := crossoverGaussianBlockLaw (l j+1)
  have hm' : AEStronglyMeasurable (fun z ↦ ‖U z‖^(n*2)) ((ν.prod ν).map T) := hT.map_eq.symm ▸ hm
  refine ⟨(integrable_map_measure hm' hT.measurable.aemeasurable).mp (hT.map_eq.symm ▸ hI),?_⟩
  change (∫ x,‖U (T x)‖^(n*2) ∂ν.prod ν)≤M
  rw [← integral_map hT.measurable.aemeasurable hm',hT.map_eq]
  exact hub

end NHBandPoisson
