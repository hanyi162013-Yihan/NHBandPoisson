module

public import NHBandPoisson.ExpandedPoissonTail

/-! Quantitative pointwise form of (7.3). The powers here come from the
block and coordinate truncations in the estimate for the discarded rows. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {δ : ℝ}

/-- The discarded mass has a common envelope, independent of the threshold. -/
theorem disk_envelope (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ K > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ z : ℂ, ∀ r : ℝ, ball z r ⊆ bulk δ →
      (∫⁻ p in openSpectralDiskEvent z r,probeTailEnvelope p ∂openSpectralCountingLaw W n) ≤
        ENNReal.ofReal (K*((W*n:ℕ):ℝ)) * volume (ball z r) := by
  obtain ⟨A,hA,c,hc,N,hN⟩ := poisson_path_ratios.1 δ hδ hδ'
  obtain ⟨F,hF,N',hN'⟩ := poisson_path_ratios.2 δ hδ hδ'
  obtain ⟨C,hC,_,_,R,_,hInv,_⟩ := exists_secondInverseMarkBounds hδ hδ'
  obtain ⟨D,hD,_,_,_,_,R',_,hd,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
  let E := (2*(↑(1:ℕ):ℝ)+1)*A + 3*F + A*(2*(1+c⁻¹))
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨C + 1/Real.pi + E + E + 2*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,eventually_ge_atTop N',
    eventually_ge_atTop R,eventually_ge_atTop R'] with W hW hw hw' hR hR'
  intro n hn hn' z r hz
  refine probeTailEnvelope_disk hW (hW.trans hn) hC hD hE (hR.trans hn) hInv hz ?_ ?_
  · intro w hw''
    refine hd W n hW (hR'.trans hn) w ?_
    change ‖w‖^2 ≤ 1 - δ/2
    linarith [show ‖w‖^2 ≤ 1 - δ from hz hw'']
  · intro i w hw''
    exact probeTailCost_mean_le hW i w hA hc hF
      (hN W n hw hW hn hn' w (hz hw'') i)
      (hN' W n hw' hW hn hn' w (hz hw'') i)

theorem derivative_tail (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ j : Site W n, ∀ A : ℝ, 1 ≤ A →
      U j z {p | B z p ≤ W / (1024*A^32)} ≤ ENNReal.ofReal (C/A) := by
  obtain ⟨K,hK,h⟩ := disk_envelope (by positivity : 0 < δ/2) (by linarith)
  refine ⟨Real.pi*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with W hW hw
  intro n hn hn' z hz j A hA
  have ha : 0 < A := zero_lt_one.trans_le hA
  have ht : (W:ℝ)/(1024*A^32) < probeTailThreshold A * W := by
    have he : probeTailThreshold A * W = (W:ℝ)/(512*A^32) := by
      unfold probeTailThreshold probeBlockFactor
      rw [inv_mul_eq_div]
      congr 1
      ring
    rw [he]
    apply div_lt_div_of_pos_left (by exact_mod_cast hW) (by positivity)
    linarith [show 0 < A^32 by positivity]
  rw [mul_div_assoc]
  refine (measure_mono (fun _ hp ↦ lt_of_le_of_lt hp ht)).trans
    (U_derivative_le_of_disk hW (hW.trans hn) j (by linarith : δ/2 < δ)
      (by positivity : 0 ≤ K/A) ?_ hz)
  intro y r _ hy
  exact probeDerivativeShare_disk hW hn hA (inv_mul_eq_div A K).le (hw n hn hn' y r hy)

theorem derivative_first (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, W ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ j : Site W n,
        (∫⁻ p, ENNReal.ofReal (B z p) ∂M j z) ≤ ENNReal.ofReal (C*W) := by
  obtain ⟨C,hC,R,h⟩ := poisson_lemma7_1.1 δ hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop R] with W hW hw
  intro n hn hn' z hz j
  have h₀ : ((W*n:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW (hW.trans hn)).ne'
  apply (ENNReal.mul_le_mul_iff_right h₀ (ENNReal.natCast_ne_top _)).mp
  rw [derivative_mean hW (hW.trans hn)]
  refine (h W n hw hW hn hn' z hz).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*W),ENNReal.ofReal_natCast,mul_comm]

end NHBandPoisson.ExpandedPoisson
