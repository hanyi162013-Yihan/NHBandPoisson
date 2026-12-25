module

public import NHBandPoisson.PoissonDirectionRing
public import NHBandPoisson.RevisedCorePowerRegularity

/-! Equation (6.5) for the entire ring. The margin depends only on the
bulk disk. Every polynomial order is available for that same margin,
simultaneously across the observation blocks. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


open DirectionRing

def periodicColumnEnergy (w : ℂ) (v : BandVector W n) (a : Fin n) :=
  3*‖w‖^2*blockMass v a / neighborhoodMass v a

theorem periodicColumnEnergy_violation (w : ℂ) (v : BandVector W n) {c : ℝ} (hc : c ≤ 1)
    (a : Fin n) (h : 1-c < periodicColumnEnergy w v a) : (w,v) ∈ violation c := by
  have hn : 0 ≤ neighborhoodMass v a := by
    unfold neighborhoodMass blockMass
    positivity
  have hp : 0 < neighborhoodMass v a := by
    by_contra! h0
    rw [periodicColumnEnergy,le_antisymm h0 hn,div_zero] at h
    linarith
  exact ⟨a,(lt_div_iff₀ hp).mp h⟩

theorem periodicColumn_max_le {k : ℕ} (hW : 0<W) (w : ℂ) (i : Site W (k+1))
    {c : ℝ} (hc : c ≤ 1) :
    matrixLaw W (k+1) {X | ∃ a, 1-c < periodicColumnEnergy w (revisedCoreColumn X w i) a} ≤
      risk i c w := by
  apply measure_mono_ae
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW w i,
    ae_ring_shiftedBandMatrix_det_ne_zero hW w] with X hB hA
  rintro ⟨a,ha⟩
  have he : pinnedRowCandidate X w i = pinnedRowResidual X w i • revisedCoreColumn X w i :=
    pinnedRowCandidate_eq_residual_smul_resolventColumn X w i hB hA
  have hr : pinnedRowResidual X w i ≠ 0 := by
    intro h0
    have h1 := pinnedRowCandidate_at_pin X w i
    rw [he,h0,zero_smul,Pi.zero_apply] at h1
    exact zero_ne_one h1
  change (w,pinnedRowCandidate X w i) ∈ violation c
  rw [he,violation_smul _ _ _ hr]
  exact periodicColumnEnergy_violation w _ hc a ha

theorem periodic_risk_power {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n, risk i c w ≤ ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨c,hc,hr⟩ := periodic_risk_all hδ hδ'
  refine ⟨c,hc,fun K ↦ ?_⟩
  filter_upwards [hr (K+1),eventually_ge_atTop 12] with W h hW n hn hn' w hw i
  refine (h n (by omega) hn' i w hw).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 0 < W := by omega
  have hW' : (12:ℝ) ≤ W := by exact_mod_cast hW
  rw [pow_succ]
  field_simp
  exact hW'

theorem direction_ring_max_regularity {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ w ∈ bulk δ, ∀ i : Site W n,
        matrixLaw W n {X | ∃ a,1-c < periodicColumnEnergy w (revisedCoreColumn X w i) a} ≤
          ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨c,hc,hr⟩ := periodic_risk_power hδ hδ'
  refine ⟨c,hc,fun K ↦ ?_⟩
  filter_upwards [hr K,eventually_ge_atTop 1] with W h hW n hn hn' w hw i
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  exact (periodicColumn_max_le hW w i hc.2).trans (h _ hn hn' w hw i)

theorem revisedCore_power_ring : RevisedCorePowerRing := by
  intro δ hδ hδ'
  obtain ⟨c,hc,hr⟩ := periodic_risk_power hδ hδ'
  refine ⟨c,hc,fun K ↦ ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hr K)
  refine ⟨M,?_⟩
  intro W n hm hw hn _ w hzw L s h hL i a ha hb
  exact (event_column hw h a ha hb i w hc.2).trans (hM W hm L (by omega) hL w hzw _)

end NHBandPoisson

