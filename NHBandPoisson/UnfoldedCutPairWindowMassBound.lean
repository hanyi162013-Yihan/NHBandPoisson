module

public import NHBandPoisson.SingleCutLipschitzLaplaceRate
public import NHBandPoisson.SingleCutBorelWindowComparison
public import NHBandPoisson.PartitionWindowMomentPoissonError

/-! A common area bound for the two spectra in the single-cut
coupling, uniformly under the periodic unfolding. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1000000 in
theorem integral_cutPair_unfoldedWindowCount_le_density {W L : ℕ}
    (hW : 0<W) (hL : 0<L) {c C s : ℝ} (hc : 0<c) (hC : 0≤C) (hs : 0<s)
    (hsN : c*((W*L:ℕ):ℝ)≤s^2) (z : ℂ) {B : Set ℂ} {R : ℝ} (hB : MeasurableSet B)
    (hSub : B⊆closedBall (0:ℂ) R)
    (hRing : ∀ u∈B,finiteRingDensity W L (z+u/(s:ℂ))≤ENNReal.ofReal C)
    (hOpen : ∀ u∈B,finiteOpenDensity W L (z+u/(s:ℂ))≤ENNReal.ofReal C) :
    (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ)+
      (scaledBandWindowCount s z B (cutPeriodicWrap A):ℝ) ∂matrixLaw W L)≤
      (2*C/c)*volume.real B := by
  let N : ℝ := ((W*L:ℕ):ℝ)
  let Q (u : ℂ) := z+u/(s:ℂ)
  let μ := matrixLaw W L
  let μ' := openMatrixLaw W L
  let Z := cutPeriodicWrap (W:=W) (ℓ:=L)
  let G (A : BandMatrix W L) := (scaledBandWindowCount s z B A:ℝ)
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hFactor : N/s^2≤1/c := by
    calc
      _≤N/(c*N) := div_le_div_of_nonneg_left hN.le (mul_pos hc hN) hsN
      _=_ := by field_simp [hc.ne',hN.ne']
  have hFin : volume B≠∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne (measure_mono hSub)
  have hMeas {d : ℂ→ℝ} (hd : Continuous d) (hD : ∀ u∈B,d (Q u)≤C) :
      (N/s^2)*(∫ u in B,d (Q u))≤(C/c)*volume.real B := by
    have hdQ : Continuous (fun u ↦ d (Q u)) := hd.comp (continuous_const.add (continuous_id.div_const _))
    have hI : IntegrableOn (fun u ↦ d (Q u)) B (volume : Measure ℂ) :=
      (hdQ.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set hSub
    have hU := integral_mono_ae hI (integrableOn_const hFin : IntegrableOn (fun _ : ℂ ↦ C) B volume)
      ((ae_restrict_mem hB).mono hD)
    rw [setIntegral_const,smul_eq_mul] at hU
    calc
      _≤(N/s^2)*(volume.real B*C) := mul_le_mul_of_nonneg_left hU (by positivity)
      _≤(1/c)*(volume.real B*C) := mul_le_mul_of_nonneg_right hFactor (mul_nonneg measureReal_nonneg hC)
      _=_ := by ring
  have hA : (∫ A,G A ∂μ)≤(C/c)*volume.real B := by
    change (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂matrixLaw W L)≤_
    rw [integral_scaledRingWindowCount_eq_density hW hL hs z hB]
    exact hMeas (continuous_finiteRingDensity_toReal hW hL) (fun u hu ↦ ENNReal.toReal_le_of_le_ofReal hC (hRing u hu))
  have hO : (∫ A,G A ∂μ')≤(C/c)*volume.real B := by
    change (∫ A : BandMatrix W L,(scaledBandWindowCount s z B A:ℝ) ∂openMatrixLaw W L)≤_
    rw [integral_scaledOpenWindowCount_eq_density hW hL hs z hB]
    exact hMeas (continuous_finiteOpenDensity_toReal hW hL) (fun u hu ↦ ENNReal.toReal_le_of_le_ofReal hC (hOpen u hu))
  have hZ : MeasurePreserving Z μ μ' := measurePreserving_cutPeriodicWrap _ _
  have hGI : Integrable G μ := integrable_scaledBandWindowCount_real _ s z hB
  have hGO : Integrable G μ' := integrable_scaledBandWindowCount_real _ s z hB
  have hGZ : Integrable (fun A ↦ G (Z A)) μ := hZ.integrable_comp_of_integrable hGO
  have he : (∫ A,G (Z A) ∂μ)=∫ A,G A ∂μ' := by
    rw [← hZ.map_eq,integral_map hZ.measurable.aemeasurable]
    exact hZ.map_eq ▸ hGO.aestronglyMeasurable
  change (∫ A,G A+G (Z A) ∂μ)≤_
  rw [integral_add hGI hGZ,he]
  exact (add_le_add hA hO).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem exists_cutPair_unfoldedWindow_pairMean_upper {δ c : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    {ν : ℕ→ℂ→ℝ} (hν : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤ν W z) :
    ∃ C≥0,∀ W L : ℕ→ℕ,
      (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
      SingleCutBandwidthScale W L → ∀ R≥0,
      ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U → U⊆closedBall (0:ℂ) R →
        let s := Real.sqrt (((W n*L n:ℕ):ℝ)*ν (W n) z)
        (∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)+
          (scaledBandWindowCount s z U (cutPeriodicWrap A):ℝ) ∂matrixLaw (W n) (L n))≤C*volume.real U := by
  obtain ⟨C,hC,hDensity⟩ := exists_uniform_eventually_cutPair_density_upper hδ hδ'
  refine ⟨2*C/c,by positivity,?_⟩
  intro W L hW hL hN hScale R hR
  let N (n : ℕ) : ℝ := ((W n*L n:ℕ):ℝ)
  let t (n : ℕ) := Real.sqrt (N n*c)
  obtain ⟨ht,htTop,_⟩ := singleCut_unfoldingScale hc W L (fun _ ↦ c) hW hL (fun _ ↦ le_rfl) hN hScale
  filter_upwards [hDensity W L hW hL hN hScale,htTop.eventually_ge_atTop (8*R/δ)] with n hDen htBig z hz U hU hSub
  intro s
  have hW₀ : 0<W n := Nat.succ_le_iff.mp (hW n)
  have hL₀ : 0<L n := (by decide : 0<4).trans_le (hL n)
  have hN₀ : 0≤N n := Nat.cast_nonneg _
  have hν' := hν _ (hW n) z hz
  have htS : t n≤s := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hν' hN₀)
  have hs : 0<s := (ht n).trans_le htS
  have hsN : c*N n≤s^2 := by
    have he : s^2=N n*ν (W n) z := Real.sq_sqrt (mul_nonneg hN₀ (hc.le.trans hν'))
    rw [he,mul_comm c]
    exact mul_le_mul_of_nonneg_left hν' hN₀
  have hRsmall : R/s≤δ/8 := by
    apply (div_le_iff₀ hs).mpr
    have he := (div_le_iff₀ hδ).mp (htBig.trans htS)
    linarith
  have hMem (u : ℂ) (hu : u∈U) : z+u/(s:ℂ)∈bulk (δ/2) := by
    have hu' : ‖u‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hSub hu
    have hGeo : (‖u‖+0)/s≤δ/8 := by
      rw [add_zero]
      exact (div_le_div_of_nonneg_right hu' hs.le).trans hRsmall
    exact unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo (mem_closedBall_self (by rw [zero_div]))
  exact integral_cutPair_unfoldedWindowCount_le_density hW₀ hL₀ hc hC hs hsN z hU hSub
    (fun u hu ↦ (hDen _ (hMem u hu)).1) (fun u hu ↦ (hDen _ (hMem u hu)).2)

end NHBandPoisson
