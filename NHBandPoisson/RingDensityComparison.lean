module

public import NHBandPoisson.PinnedWeightMeanComparison
public import NHBandPoisson.PinnedWeightPolynomialBound
public import NHBandPoisson.FiniteDensityRegularity
public import NHBandPoisson.SiteMinorSpatialDecay

/-! Comparison of two finite-ring mean densities by pinning both
rings in the middle of the same open interval. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix

namespace NHBandPoisson

private theorem continuous_le_of_ae_on_open {f : ℂ → ℝ} (hf : Continuous f)
    {S : Set ℂ} (hS : IsOpen S) (b : ℝ)
    (h : ∀ᵐ z : ℂ ∂volume, z∈S → f z≤b) (z : ℂ) (hz : z∈S) :
    f z≤b := by
  by_contra hn
  let U := S ∩ {z | b<f z}
  have hU : IsOpen U := hS.inter (isOpen_lt continuous_const hf)
  have hNe : U.Nonempty := ⟨z,hz,lt_of_not_ge hn⟩
  have hZero : (volume : Measure ℂ) U=0 := by
    have hAe : ∀ᵐ w : ℂ ∂volume, w∉U := h.mono (fun w hw hW ↦ (not_lt_of_ge (hw hW.1)) hW.2)
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hAe
  exact (hU.measure_pos (volume : Measure ℂ) hNe).ne' hZero

theorem exists_finiteRingDensity_comparison {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ c>0, ∀ W : ℕ, 0<W → ∀ ℓ L : ℕ, 6≤ℓ → ℓ≤L → ∀ z∈bulk δ,
      |(finiteRingDensity W ℓ z).toReal-(finiteRingDensity W L z).toReal|≤
        C*(W:ℝ)^636*Real.exp (-c*(ℓ:ℝ)/W) := by
  obtain ⟨q,hq,hq',C,hC,c,hc,hDecay⟩ := exists_siteMinor_spatialDecay_allWidths
    (show 0<δ/2 by positivity) (show δ/2≤1 by linarith)
  let C₀ := pinnedWeightDecayConstant C c
  let c₀ := c/1536
  have hC₀ : 0<C₀ := pinnedWeightDecayConstant_pos C hc
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  refine ⟨2*C₀/Real.pi,by positivity,c₀,hc₀,?_⟩
  intro W hW ℓ L hℓ hL z hz
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, ℓ=m+3 := ⟨ℓ-3,by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, L=n+3 := ⟨L-3,by omega⟩
  let r := m+2
  let a : Site W r := (⟨r/2,by unfold r; omega⟩,⟨0,hW⟩)
  let D := blockDistanceToIntervalEnds a.1-1
  have hD : m+3≤8*D := by
    unfold D blockDistanceToIntervalEnds
    change m+3≤8*(min ((m+2)/2) (m+2-1-(m+2)/2)-1)
    omega
  have ha : 0<blockDistanceToIntervalEnds a.1 := by omega
  have hm : 0+r≤m+3 := by unfold r; omega
  have hn : 0+r≤n+3 := by unfold r; omega
  have hm' : r<m+3 := by unfold r; omega
  have hn' : r<n+3 := by unfold r; omega
  let i := boxIntervalSiteEmbedding W 0 hm a
  let j := boxIntervalSiteEmbedding W 0 hn a
  let F (w : ℂ) := (finiteRingDensity W (m+3) w).toReal
  let G (w : ℂ) := (finiteRingDensity W (n+3) w).toReal
  let S : Set ℂ := {w | ‖w‖^2<1-δ/2}
  let t := (c/12)/(W:ℝ)
  let B := C₀*(W:ℝ)^636*Real.exp (-c₀*((m+3:ℕ):ℝ)/W)/Real.pi
  have hB : 0≤B := by unfold B; positivity
  have hS : IsOpen S := isOpen_lt (continuous_norm.pow (2:ℕ)) continuous_const
  have hzS : z∈S := by
    change ‖z‖^2≤1-δ at hz
    change ‖z‖^2<1-δ/2
    linarith
  have hF : Continuous F := continuous_finiteRingDensity_toReal hW (by omega)
  have hG : Continuous G := continuous_finiteRingDensity_toReal hW (by omega)
  have hExp : Real.exp (-(t*(D:ℝ))/16)≤Real.exp (-c₀*((m+3:ℕ):ℝ)/W) := by
    have hD' : ((m+3:ℕ):ℝ)/8≤(D:ℝ) := by
      have h' : ((m+3:ℕ):ℝ)≤8*(D:ℝ) := by exact_mod_cast hD
      linarith
    have ht : 0≤t := by unfold t; positivity
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -(t*(((m+3:ℕ):ℝ)/8))/16 := by gcongr
      _ = _ := by unfold t c₀; ring
  have hBound : pinnedWeightLocalityPrefactor W 1 C c*Real.exp (-(t*(D:ℝ))/16)/Real.pi≤B := by
    unfold B
    exact div_le_div_of_nonneg_right (mul_le_mul
      (pinnedWeightLocalityPrefactor_le_polynomial hW (by decide) C hc) hExp (Real.exp_nonneg _) (by positivity))
      Real.pi_pos.le
  have hA : ∀ᵐ w : ℂ ∂volume, w∈S → |F w-G w|≤2*B := by
    filter_upwards [ae_finiteRingDensity_toReal_eq_pinnedWeightMean hW (by omega : 4≤m+3) i,
      ae_finiteRingDensity_toReal_eq_pinnedWeightMean hW (by omega : 4≤n+3) j] with w h₁ h₂ hw
    have hw' : ‖w‖^2≤1-δ/2 := le_of_lt hw
    have hw₁ : ‖w‖≤1 := by nlinarith [norm_nonneg w]
    obtain ⟨hOpen,hRing⟩ := hDecay W hW w hw'
    have hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance w a q C c := hOpen r a
    have hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance w i q C c := hRing m i
    have hFull' : BoxMinorEntryDecay (matrixLaw W (n+3)) cyclicBlockDistance w j q C c := hRing n j
    have h₁' := (abs_pinnedWeightMean_ring_interval_sub_le hW w hw₁ 0 hm hm' a ha 1
      (by decide) (by decide) hq (by linarith) hC hc hSub hFull).trans hBound
    have h₂' := (abs_pinnedWeightMean_ring_interval_sub_le hW w hw₁ 0 hn hn' a ha 1
      (by decide) (by decide) hq (by linarith) hC hc hSub hFull').trans hBound
    change |(finiteRingDensity W (m+3) w).toReal-(finiteRingDensity W (n+3) w).toReal|≤_
    rw [h₁,h₂]
    refine (abs_sub_le _ (pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a 1 w) _).trans ?_
    have h₂'' : |pinnedWeightMean OpenAdjacent (openMatrixLaw W r) a 1 w-
        pinnedWeightMean Adjacent (matrixLaw W (n+3)) j 1 w|≤B := by
      rw [abs_sub_comm]
      exact h₂'
    exact (add_le_add h₁' h₂'').trans_eq (two_mul _).symm
  have h := continuous_le_of_ae_on_open (continuous_abs.comp (hF.sub hG)) hS (2*B) hA z hzS
  refine h.trans_eq ?_
  unfold B
  ring

end NHBandPoisson
