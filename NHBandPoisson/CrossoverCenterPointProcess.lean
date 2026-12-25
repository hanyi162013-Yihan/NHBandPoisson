module

public import NHBandPoisson.CrossoverCenterWindowConfigurationLimit
public import NHBandPoisson.PlanarLocalVariationLimit

/-! The spectral-center crossover defines a single planar process law
for each critical aspect ratio. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

def crossoverCenterSpectralLaw (l k : ℕ) : ProbabilityMeasure PlanarVagueMeasure :=
  scaledBandSpectralPointProcessLaw (matrixLaw (1+k) (l+1)) (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) 0

theorem crossoverCenterSpectralLaw_map_restrict (l k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) :
    (crossoverCenterSpectralLaw l k:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B) =
      (bandWindowStateLaw (matrixLaw (1+k) (l+1)) (Real.sqrt ((l+1:ℝ)*(1+k:ℕ))) 0 B).map
        FinitePlanarPoisson.configuration := by
  let s := Real.sqrt ((l+1:ℝ)*(1+k:ℕ))
  rw [bandWindowStateLaw_map_configuration _ _ _ hB]
  change ((matrixLaw (1+k) (l+1)).map
    (PlanarVagueMeasure.ofFinite ∘ fun A j ↦ (s:ℂ)*(orderedEigenvalues A j-0))).map
      (fun p ↦ p.restrict B)=_
  rw [Measure.map_map (PlanarVagueMeasure.measurable_restrict hB)
    (PlanarVagueMeasure.continuous_ofFinite.measurable.comp (measurable_scaledBandEigenvalues s 0))]
  rfl

theorem exists_crossoverCenterPointProcess_for_schedule
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ)) :
    ∃ ν : ProbabilityMeasure PlanarVagueMeasure,
      Tendsto (fun n ↦ crossoverCenterSpectralLaw (l n) (k n)) atTop (𝓝 ν) ∧
      ∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B →
        Tendsto (fun n ↦ tvDist
          ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
          ((ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0) := by
  apply exists_planarProcess_of_local_tvDist_tendsto_zero
  intro B hB hBound
  simpa only [crossoverCenterSpectralLaw_map_restrict _ _ hB] using
    exists_crossoverCenterWindowConfigurationLimit l k hl hk hτ hRatio hB hBound

private theorem crossoverCenterPointProcess_scheduleIndependent
    (l k l' k' : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hl' : Tendsto l' atTop atTop) (hk' : Tendsto k' atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ))
    (hRatio' : Tendsto (fun n ↦ (l' n+1:ℝ)/(((1+k' n:ℕ):ℝ))) atTop (𝓝 τ))
    {ν ν' : ProbabilityMeasure PlanarVagueMeasure}
    (hν : Tendsto (fun n ↦ crossoverCenterSpectralLaw (l n) (k n)) atTop (𝓝 ν))
    (hν' : Tendsto (fun n ↦ crossoverCenterSpectralLaw (l' n) (k' n)) atTop (𝓝 ν')) :
    ν=ν' := by
  let L (n : ℕ) := if n%2=0 then l (n/2) else l' (n/2)
  let K (n : ℕ) := if n%2=0 then k (n/2) else k' (n/2)
  have hHalf : Tendsto (fun n : ℕ ↦ n/2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (2*b)).mono fun n hn ↦ by omega
  have hL : Tendsto L atTop atTop := by
    intro U hU
    change ∀ᶠ n in atTop,L n∈U
    filter_upwards [(hl.comp hHalf).eventually hU,(hl'.comp hHalf).eventually hU] with n hn hn'
    by_cases h : n%2=0
    · rw [show L n=_ from ite_eq_left h]
      exact hn
    · rw [show L n=_ from ite_eq_right h]
      exact hn'
  have hK : Tendsto K atTop atTop := by
    intro U hU
    change ∀ᶠ n in atTop,K n∈U
    filter_upwards [(hk.comp hHalf).eventually hU,(hk'.comp hHalf).eventually hU] with n hn hn'
    by_cases h : n%2=0
    · rw [show K n=_ from ite_eq_left h]
      exact hn
    · rw [show K n=_ from ite_eq_right h]
      exact hn'
  have hA : Tendsto (fun n ↦ (L n+1:ℝ)/(((1+K n:ℕ):ℝ))) atTop (𝓝 τ) := by
    intro U hU
    change ∀ᶠ n in atTop,(L n+1:ℝ)/(((1+K n:ℕ):ℝ))∈U
    filter_upwards [(hRatio.comp hHalf).eventually hU,(hRatio'.comp hHalf).eventually hU] with n hn hn'
    unfold L K
    split_ifs <;> assumption
  obtain ⟨ρ,hρ,_⟩ := exists_crossoverCenterPointProcess_for_schedule L K hL hK hτ hA
  have hEven : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have hOdd : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have h₁ : Tendsto (fun n ↦ crossoverCenterSpectralLaw (l n) (k n)) atTop (𝓝 ρ) := by
    refine (hρ.comp hEven).congr fun n ↦ ?_
    have he : (2*n)%2=0 := by omega
    have hd : (2*n)/2=n := by omega
    simp only [comp_apply,L,K,he,ite_true,hd]
  have h₂ : Tendsto (fun n ↦ crossoverCenterSpectralLaw (l' n) (k' n)) atTop (𝓝 ρ) := by
    refine (hρ.comp hOdd).congr fun n ↦ ?_
    have he : (2*n+1)%2≠0 := by omega
    have hd : (2*n+1)/2=n := by omega
    simp only [comp_apply,L,K,he,ite_false,hd]
  exact (tendsto_nhds_unique hν h₁).trans (tendsto_nhds_unique hν' h₂).symm

def IsCrossoverCenterPointProcess (τ : ℝ) (ν : ProbabilityMeasure PlanarVagueMeasure) : Prop :=
  ∀ (l k : ℕ→ℕ),Tendsto l atTop atTop → Tendsto k atTop atTop →
    Tendsto (fun n ↦ (l n+1:ℝ)/(((1+k n:ℕ):ℝ))) atTop (𝓝 τ) →
    Tendsto (fun n ↦ crossoverCenterSpectralLaw (l n) (k n)) atTop (𝓝 ν) ∧
    ∀ {B : Set ℂ},MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ tvDist
        ((crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))
        ((ν:Measure PlanarVagueMeasure).map (fun p ↦ p.restrict B))) atTop (𝓝 0)

theorem existsUnique_crossoverCenterPointProcess {τ : ℝ} (hτ : 0<τ) :
    ∃! ν : ProbabilityMeasure PlanarVagueMeasure,IsCrossoverCenterPointProcess τ ν := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule 0 hτ
  let l n := 1+L n
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) hL
  have hA : Tendsto (fun n ↦ (l n+1:ℝ)/(((1+id n:ℕ):ℝ))) atTop (𝓝 τ) := by
    simpa only [l,Nat.cast_add,Nat.cast_one,Nat.zero_add,id_eq] using hRatio
  obtain ⟨ν,hν,_⟩ := exists_crossoverCenterPointProcess_for_schedule l id hl tendsto_id hτ hA
  refine ⟨ν,?_,fun ρ hρ ↦ tendsto_nhds_unique (hρ l id hl tendsto_id hA).1 hν⟩
  intro l' k' hl' hk' hA'
  obtain ⟨ρ,hρ,hLocal⟩ := exists_crossoverCenterPointProcess_for_schedule l' k' hl' hk' hτ hA'
  have h := crossoverCenterPointProcess_scheduleIndependent
    l' k' l id hl' hk' hl tendsto_id hτ hA' hA hρ hν
  exact h ▸ ⟨hρ,hLocal⟩

end NHBandPoisson
