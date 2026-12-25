module

public import NHBandPoisson.PoissonDirectionRingCancellation
public import NHBandPoisson.PoissonDirectionRingDimension

/-! The periodic exceptional probability in (6.5). Apply the marked
intensity bound to tests supported in the bulk and then pass to
every spectral point by lower semicontinuity. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W : ℕ}

theorem risk_of_tests {δ c : ℝ} (i : Site W ℓ) (B : ℝ≥0∞)
    (h : ∀ f : ℂ → ℝ≥0∞, Measurable f → (∀ z,z∉bulk δ → f z=0) →
      (∫⁻ z,risk i c z * f z) ≤ B * ∫⁻ z, f z) :
    ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ → risk i c z ≤ B := by
  let S := bulk δ
  have hS : MeasurableSet S := measurableSet_le (continuous_norm.pow 2).measurable measurable_const
  have hm : S.indicator (risk i c) ≤ᵐ[(volume : Measure ℂ)] S.indicator (fun _ ↦ B) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((measurable_risk i c).indicator hS)
    intro U hU _
    let f := (S ∩ U).indicator (fun _ ↦ (1:ℝ≥0∞))
    have hf : Measurable f := measurable_const.indicator (hS.inter hU)
    have he (g : ℂ → ℝ≥0∞) (z : ℂ) :
        U.indicator (S.indicator g) z = g z * f z := by
      by_cases hs : z∈S <;> by_cases hu : z∈U <;> simp [f,hs,hu]
    rw [← lintegral_indicator hU,← lintegral_indicator hU]
    simp_rw [he]
    rw [lintegral_const_mul _ hf]
    exact h f hf fun z hz ↦ indicator_of_notMem (fun h ↦ hz h.1) _
  filter_upwards [hm] with z hz
  intro h
  rw [indicator_of_mem h,indicator_of_mem h] at hz
  exact hz

set_option maxHeartbeats 1100000 in
theorem periodic_risk_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → n ≤ W^2 →
      ∀ i : Site W n, ∀ z ∈ bulk δ, risk i c z ≤ ENNReal.ofReal (12/(W:ℝ)^K) := by
  obtain ⟨c,hc,he⟩ := count_tail_all (by positivity : 0 < δ/2) (by linarith)
  refine ⟨c,hc,fun K ↦ ?_⟩
  filter_upwards [he ((K:ℝ)+11),eventually_ge_atTop 2] with W h hW n hn hn' i z hz
  obtain ⟨m,rfl⟩ : ∃ m,W=m+2 := ⟨W-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  have hwp : 0<m+2 := by omega
  have hs : ((k+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ)^2 := by exact_mod_cast hn'
  apply risk_everywhere hwp i c (δ:=δ/2) _ z (lt_of_le_of_lt hz (by linarith))
  apply risk_of_tests i
  intro f hf hf₀
  have hSupp (z : ℂ) (hz : 1<‖z‖) : f z=0 := by
    apply hf₀
    intro hh
    change ‖z‖^2 ≤ 1-δ/2 at hh
    nlinarith [sq_nonneg (‖z‖-1)]
  have hB := row_gamma hwp hn i c hf hSupp
  simp_rw [cancel_row hwp hn i c _ hf] at hB
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_congr_ae (ae_lineTest hwp hn i c hf)] at hB
  have hT := h m k rfl hn hs i hf hf₀
  have hOrd := ordinary_bound hwp hn i hf
  have hDim := dimension_loss_all m (k+1) (m+2) rfl hs K
  have hp : ENNReal.ofReal Real.pi⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_le_mul_iff_right hp ENNReal.ofReal_ne_top).mp
  refine hB.trans ((mul_le_mul' le_rfl (hT.trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hOrd)))).trans ?_)
  rw [← mul_assoc (ENNReal.ofReal Real.pi⁻¹)]
  refine le_trans ?_ (mul_le_mul' hDim le_rfl)
  apply le_of_eq
  ac_rfl

theorem periodic_risk {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → n ≤ W^2 →
      ∀ i : Site W n, ∀ z ∈ bulk δ, risk i c z ≤ ENNReal.ofReal (12/(W:ℝ)^3) := by
  obtain ⟨c,hc,h⟩ := periodic_risk_all hδ hδ'
  exact ⟨c,hc,h 3⟩

end NHBandPoisson.DirectionRing

