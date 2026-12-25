module

public import NHBandPoisson.MarkedSpectralWindowCount
public import NHBandPoisson.PoissonWindowRareEventMass

/-! Count events on two Borel windows can differ only when there
is a point in their symmetric difference. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

theorem measureReal_symmDiff_le_integral_of_count
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E D : Set Ω} (hE : MeasurableSet E) (hD : MeasurableSet D) {N : Ω→ℕ}
    (hN : Integrable (fun x ↦ (N x:ℝ)) μ) (hPositive : ∀ x∈E∆D,0<N x) :
    μ.real (E∆D)≤∫ x,(N x:ℝ) ∂μ := by
  rw [← integral_indicator_one (hE.symmDiff hD)]
  apply integral_mono ((integrable_const (1:ℝ)).indicator (hE.symmDiff hD)) hN
  intro x
  by_cases hx : x∈E∆D
  · rw [indicator_of_mem hx]
    change (1:ℝ)≤(N x:ℝ)
    exact_mod_cast Nat.succ_le_iff.mpr (hPositive x hx)
  · rw [indicator_of_notMem hx]
    exact Nat.cast_nonneg _

private theorem count_ne_zero_of_mem_event_symmDiff {Ω : Type*}
    (E D N : Ω→ℕ) (m : ℕ) (hAgree : ∀ x,N x=0 → E x=D x) {x : Ω}
    (hx : x∈{a | E a=m}∆{a | D a=m}) : 0<N x := by
  apply Nat.pos_of_ne_zero
  intro hZero
  have hEq := hAgree x hZero
  rcases hx with h | h
  · apply h.2
    change D x=m
    rw [← hEq]
    exact h.1
  · apply h.2
    change E x=m
    rw [hEq]
    exact h.1

theorem abs_scaledBandWindowCountEvent_variation_le_mean {W L : ℕ}
    (μ : Measure (BandMatrix W L)) [IsFiniteMeasure μ] (s : ℝ) (z : ℂ)
    {B D : Set ℂ} (hB : MeasurableSet B) (hD : MeasurableSet D) (m : ℕ) :
    μ.real ({A | scaledBandWindowCount s z B A=m}∆{A | scaledBandWindowCount s z D A=m})≤
      ∫ A,(scaledBandWindowCount s z (B∆D) A:ℝ) ∂μ := by
  have hE : MeasurableSet {A : BandMatrix W L | scaledBandWindowCount s z B A=m} :=
    measurableSet_eq_fun (measurable_scaledBandWindowCount s z hB) measurable_const
  have hF : MeasurableSet {A : BandMatrix W L | scaledBandWindowCount s z D A=m} :=
    measurableSet_eq_fun (measurable_scaledBandWindowCount s z hD) measurable_const
  apply measureReal_symmDiff_le_integral_of_count μ hE hF
    (integrable_scaledBandWindowCount_real μ s z (hB.symmDiff hD))
  intro A hA
  apply count_ne_zero_of_mem_event_symmDiff (scaledBandWindowCount s z B)
    (scaledBandWindowCount s z D) (scaledBandWindowCount s z (B∆D)) m _ hA
  intro a hZero
  let w (j : Fin (Fintype.card (Site W L))) := (s:ℂ)*(orderedEigenvalues a j-z)
  let ν := (PlanarVagueMeasure.ofFinite w).measure
  have hNull : ν (B∆D)=0 := by
    rw [show ν (B∆D)=(scaledBandWindowCount s z (B∆D) a:ℝ≥0∞) from
      measure_ofFinite_eq_windowCount w (hB.symmDiff hD),hZero,Nat.cast_zero]
  have hEq := measure_congr (measure_symmDiff_eq_zero_iff.mp hNull)
  change (PlanarVagueMeasure.ofFinite w).measure B=(PlanarVagueMeasure.ofFinite w).measure D at hEq
  rw [measure_ofFinite_eq_windowCount w hB,measure_ofFinite_eq_windowCount w hD] at hEq
  exact_mod_cast hEq

namespace MarkedPoissonSample

theorem spectralWindowCount_cast_eq_atoms_real {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) (x : State) :
    (spectralWindowCount B x:ℝ)=(PlanarPoissonSample.atoms (forgetLocations x)).real B := by
  obtain ⟨n,hn⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded (forgetLocations x) hB hBb
  simp only [spectralWindowCount,measureReal_def,hn,ENNReal.toReal_natCast,Nat.floor_natCast]

theorem integral_spectralWindowCount_eq_area {B : Set ℂ} (hB : MeasurableSet B)
    (hBb : Bornology.IsBounded B) :
    Integrable (fun x ↦ (spectralWindowCount B x:ℝ)) law ∧
      (∫ x,(spectralWindowCount B x:ℝ) ∂law)=volume.real B := by
  let f (x : PlanarPoissonSample.State) := PlanarPoissonSample.atoms x B
  have hf : Measurable f := PlanarPoissonSample.measurable_atoms_apply hB
  have hL : (∫⁻ x,f (forgetLocations x) ∂law)=volume B := by
    rw [← lintegral_map hf measurable_forgetLocations,map_law_forgetLocations]
    exact PlanarPoissonSample.lintegral_atoms_apply hB
  have hFinite : (∫⁻ x,f (forgetLocations x) ∂law)≠∞ :=
    hL ▸ (FinitePlanarPoisson.boundedWindow_volume_lt_top hBb).ne
  have hI : Integrable (fun x ↦ (f (forgetLocations x)).toReal) law :=
    integrable_toReal_of_lintegral_ne_top (hf.comp measurable_forgetLocations).aemeasurable hFinite
  simp_rw [spectralWindowCount_cast_eq_atoms_real hB hBb]
  refine ⟨hI,?_⟩
  change (∫ x,(f (forgetLocations x)).toReal ∂law)=(volume B).toReal
  have hAE : ∀ᵐ x ∂law,f (forgetLocations x)<∞ :=
    ae_lt_top (hf.comp measurable_forgetLocations) hFinite
  have he : (∫ x,(f (forgetLocations x)).toReal ∂law)=
      (∫⁻ x,f (forgetLocations x) ∂law).toReal :=
    integral_toReal (hf.comp measurable_forgetLocations).aemeasurable hAE
  rw [he,hL]

theorem real_spectralWindowCountEvent_variation_le_area {B D : Set ℂ}
    (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBb : Bornology.IsBounded B) (hDb : Bornology.IsBounded D) (m : ℕ) :
    law.real ({x | spectralWindowCount B x=m}∆{x | spectralWindowCount D x=m})≤volume.real (B∆D) := by
  have hE : MeasurableSet {x | spectralWindowCount B x=m} :=
    measurableSet_eq_fun (measurable_spectralWindowCount hB) measurable_const
  have hF : MeasurableSet {x | spectralWindowCount D x=m} :=
    measurableSet_eq_fun (measurable_spectralWindowCount hD) measurable_const
  have hU : Bornology.IsBounded (B∆D) := (hBb.union hDb).subset symmDiff_subset_union
  obtain ⟨hI,hMean⟩ := integral_spectralWindowCount_eq_area (hB.symmDiff hD) hU
  rw [← hMean]
  apply measureReal_symmDiff_le_integral_of_count law hE hF hI
  intro x hx
  apply count_ne_zero_of_mem_event_symmDiff (spectralWindowCount B)
    (spectralWindowCount D) (spectralWindowCount (B∆D)) m _ hx
  intro a hZero
  let ν := PlanarPoissonSample.atoms (forgetLocations a)
  have hZeroReal : ν.real (B∆D)=0 := by
    rw [← spectralWindowCount_cast_eq_atoms_real (hB.symmDiff hD) hU,hZero,Nat.cast_zero]
  have hFinite : ν (B∆D)≠∞ :=
    ne_top_of_le_ne_top hU.isCompact_closure.measure_lt_top.ne (measure_mono subset_closure)
  have hZeroMass : ν (B∆D)=0 :=
    (ENNReal.toReal_eq_zero_iff (ν (B∆D))).mp hZeroReal |>.resolve_right hFinite
  have hEq := measure_congr (measure_symmDiff_eq_zero_iff.mp hZeroMass)
  unfold spectralWindowCount
  rw [show PlanarPoissonSample.atoms (forgetLocations a) B=PlanarPoissonSample.atoms (forgetLocations a) D from hEq]

end MarkedPoissonSample

end NHBandPoisson
