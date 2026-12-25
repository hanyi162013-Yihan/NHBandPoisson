module

public import NHBandPoisson.MarkedSpectralWindowCount
public import NHBandPoisson.PhysicalLocationWholeAlmostSure
public import NHBandPoisson.ConditionedObservationLaw

/-! In the full-sequence marked coupling, actual spectral counts
eventually agree in each bounded area-continuity window. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace NHBandPoisson

abbrev WholeLocationCouplingSpace (W L : ℕ→ℕ) :=
  (MarkedPoissonSample.State×ℝ)×(∀ n,BandMatrix (W n) (L n))

theorem eventually_eq_of_natCast_tendsto {I : Type*} {l : Filter I}
    {g : I→ℕ} {k : ℕ} (h : Tendsto (fun i ↦ (g i:ℝ)) l (𝓝 (k:ℝ))) :
    ∀ᶠ i in l,g i=k := by
  filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with i hi
  change dist (g i:ℝ) (k:ℝ)<1 at hi
  rw [Real.dist_eq,abs_lt] at hi
  have h₁ : (g i:ℝ)<(k:ℝ)+1 := by linarith [hi.2]
  have h₂ : (k:ℝ)<(g i:ℝ)+1 := by linarith [hi.1]
  have h₁' : g i<k+1 := by exact_mod_cast h₁
  have h₂' : k<g i+1 := by exact_mod_cast h₂
  exact le_antisymm (Nat.le_of_lt_succ h₁') (Nat.le_of_lt_succ h₂')

theorem ae_eventually_spectralCounts_agree_of_vague
    {W L : ℕ→ℕ} (s : ℕ→ℝ) (z : ℕ→ℂ)
    (P : Measure (WholeLocationCouplingSpace W L))
    (hTarget : P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law)
    (hVague : ∀ᵐ p ∂P,Tendsto (fun n ↦ wholePeriodicBarycenterObservation (s n) (z n) (p.2 n))
      atTop (𝓝 (MarkedPoissonSample.configuration p.1.1)))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hBoundary : volume (frontier B)=0) :
    ∀ᵐ p ∂P,∀ᶠ n in atTop,scaledBandWindowCount (s n) (z n) B (p.2 n)=
      MarkedPoissonSample.spectralWindowCount B p.1.1 := by
  let T := Ioo (-1:ℝ) 2
  have hT : Icc (0:ℝ) 1⊆T := fun x hx ↦ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hInt : Icc (0:ℝ) 1⊆interior T := by rwa [isOpen_Ioo.interior_eq]
  have hProj : Measurable (fun p : WholeLocationCouplingSpace W L ↦ p.1.1) :=
    measurable_fst.comp measurable_fst
  have hNull := MarkedPoissonSample.ae_frontier_orientedSpectralWindow_null false hBoundary hInt
  have hZero := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hNull)
  have hCount := MarkedPoissonSample.ae_real_orientedSpectralWindow_eq_count false hB hBb measurableSet_Ioo hT
  have hRead := ae_of_ae_map hProj.aemeasurable (hTarget.symm ▸ hCount)
  filter_upwards [hVague,hZero,hRead] with p hp hP hC
  have hComp : IsCompact (closure (orientedSpectralWindow false B T)) :=
    isCompact_closure_orientedSpectralWindow false hBb (Metric.isBounded_Ioo (-1:ℝ) 2)
  have hCont := LocallyFiniteBorelObservation.continuousAt_windowMass
    (measurableSet_orientedSpectralWindow false hB measurableSet_Ioo) hComp hP
  have h := hCont.tendsto.comp hp
  change Tendsto (fun n ↦
      (wholePeriodicBarycenterObservation (s n) (z n) (p.2 n)).measure.real (orientedSpectralWindow false B T))
    atTop (𝓝 ((MarkedPoissonSample.configuration p.1.1).measure.real (orientedSpectralWindow false B T))) at h
  have hR (n : ℕ) : (wholePeriodicBarycenterObservation (s n) (z n) (p.2 n)).measure.real
      (orientedSpectralWindow false B T)=(scaledBandWindowCount (s n) (z n) B (p.2 n):ℝ) :=
    real_wholePeriodicBarycenter_orientedSpectralWindow _ _ _ hB measurableSet_Ioo hT
  change (MarkedPoissonSample.configuration p.1.1).measure.real (orientedSpectralWindow false B T)=
    (MarkedPoissonSample.spectralWindowCount B p.1.1:ℝ) at hC
  simp_rw [hR,hC] at h
  exact eventually_eq_of_natCast_tendsto h

end NHBandPoisson
