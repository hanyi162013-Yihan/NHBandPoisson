module

public import NHBandPoisson.SpectralStateViewsAlmostSureMatching

/-! A finite collection of views with possibly different numbers of points
can be coupled to arbitrary target configurations given finite restrictions
and convergence of the joint grid counts. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

open FinitePlanarPoisson (State configuration windowState MatchesWithin)
open PlanarVagueMeasure (ofFinite borelWindowCountVector)

set_option maxHeartbeats 2400000 in
theorem exists_fullSequenceFiniteSpectralViewsCoupling_of_diskGridCounts
    {Ω : ℕ → Type*} {C : Type*} [Fintype C] {J : ℕ → C → Type*}
    [∀ n,MeasurableSpace (Ω n)] [∀ n c,Fintype (J n c)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (Z : Y → C → PlanarVagueMeasure) (v : ℕ → Y → C → State)
    (hv : ∀ k c,Measurable (fun y ↦ v k y c))
    (hRestrict : ∀ k y c,(configuration (v k y c)).measure=(Z y c).measure.restrict (ball 0 (k:ℝ)))
    (hTargetNull : ∀ c (B : Set ℂ),MeasurableSet B → volume B=0 → ∀ᵐ y ∂ν,(Z y c).measure B=0)
    (X : ∀ n,Ω n → ∀ c,J n c → ℂ) (hX : ∀ n c,Measurable (fun a ↦ X n a c))
    (hSourceNull : ∀ n c (B : Set ℂ),MeasurableSet B → volume B=0 →
      ∀ᵐ a ∂μ n,finitePointWindowCount (X n a c) B=0)
    (hVar : ∀ k m : ℕ,0<m → ∀ ε>0,∀ᶠ n in atTop,
      ∀ S : Set (C → Fin (m*m) → ℕ),
        |((μ n).map (fun a c i ↦ finitePointWindowCount (X n a c) (diskGridCell k m i))).real S -
          (ν.map (fun y c ↦ borelWindowCountVector (diskGridCell k m) (Z y c))).real S| ≤ ε) :
    ∃ P : Measure ((Y × ℝ) × (∀ n,Ω n)),
      P.map (fun a ↦ a.1.1)=ν ∧
        (∀ n,P.map (fun a ↦ a.2 n)=μ n) ∧
        ∀ᵐ a ∂P,∀ c,Tendsto (fun n ↦ ofFinite (X n (a.2 n) c)) atTop (𝓝 (Z a.1.1 c)) := by
  let X' n (a : Ω n) c := ofFinite (X n a c)
  let u n (k : ℕ) (a : Ω n) c := windowState (ball (0:ℂ) (k:ℝ)) (X n a c)
  have hX' n : Measurable (X' n) := Measurable.of_eval fun c ↦
    PlanarVagueMeasure.continuous_ofFinite.measurable.comp (hX n c)
  have hSource n k (a : Ω n) c :
      (configuration (u n k a c)).measure=(X' n a c).measure.restrict (ball 0 (k:ℝ)) :=
    FinitePlanarPoisson.measure_configuration_windowState_eq_restrict _ measurableSet_ball _
  have hNull n c (B : Set ℂ) (hB : MeasurableSet B) (hZero : volume B=0) :
      ∀ᵐ a ∂μ n,(X' n a c).measure B=0 := by
    filter_upwards [hSourceNull n c B hB hZero] with a ha
    exact (measure_ofFinite_eq_windowCount (X n a c) hB).trans (by rw [ha,Nat.cast_zero])
  apply exists_fullSequenceSpectralStateViewsCoupling_of_diskGridCounts μ ν X' hX' u hSource hNull
    Z v hv hRestrict hTargetNull
  intro k m hm ε hε
  have hRead n : (fun a c ↦ borelWindowCountVector (diskGridCell k m) (X' n a c))=
      (fun a c i ↦ finitePointWindowCount (X n a c) (diskGridCell k m i)) := by
    funext a c i
    change ⌊((ofFinite (X n a c)).measure (diskGridCell k m i)).toReal⌋₊=_
    rw [measure_ofFinite_eq_windowCount (X n a c) (measurableSet_diskGridCell k m i),
      ENNReal.toReal_natCast,Nat.floor_natCast]
  simpa only [hRead] using hVar k m hm ε hε

end NHBandPoisson
