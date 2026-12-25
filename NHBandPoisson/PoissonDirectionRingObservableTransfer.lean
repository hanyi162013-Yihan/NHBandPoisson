module

public import NHBandPoisson.PoissonDirectionRingObservableRow

/-! A relative bound for the tilted integral on an open event controls
its probability under the deleted-row law at every interior spectral point. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

namespace OpenProfileEvent

variable {W m k : ℕ}

open scoped Topology

theorem risk_everywhere (hW : 0 < W) (i : Site W ℓ) (E : OpenProfileEvent W ℓ) {B : ℝ≥0∞} {δ : ℝ}
    (h : ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ → risk i E z ≤ B)
    (z : ℂ) (hz : ‖z‖^2 < 1-δ) : risk i E z ≤ B := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp ((Measure.dense_of_ae h) z)
  have ha : ∀ᶠ n in atTop, x n ∈ bulk δ :=
    (ht.norm.pow 2).eventually (ge_mem_nhds hz)
  let μ := matrixLaw W ℓ
  let g (w : ℂ) : BandMatrix W ℓ → ℝ≥0∞ := (event i E w).indicator (fun _ ↦ 1)
  have hg (w) : Measurable (g w) := measurable_const.indicator (measurableSet_event i E w)
  have hI (w) : (∫⁻ A,g w A ∂μ) = risk i E w := lintegral_indicator_one (measurableSet_event i E w)
  rw [← hI]
  refine le_trans ?_ ((lintegral_liminf_le (μ:=μ) (f:=fun n ↦ g (x n)) (fun n ↦ hg _)).trans
    (liminf_le_of_frequently_le' (ha.mono fun n hn ↦ (hI _).trans_le (hx n hn)).frequently))
  apply lintegral_mono_ae
  filter_upwards [ae_ringShiftedPrincipalMinor_ne_zero hW z i] with A hA
  by_cases hV : A ∈ event i E z
  · have hC : ContinuousAt (fun w ↦ pinnedRowCandidate A w i) z :=
      continuousAt_pi.mpr fun j ↦ (analyticAt_pinnedRowCandidate_coord A i j z hA).continuousAt
    have hN : ∀ᶠ n in atTop, A ∈ event i E (x n) :=
      (ht.prodMk_nhds (hC.tendsto.comp ht)).eventually ((E.open_vector).mem_nhds hV)
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hN] with n hn
    exact le_of_eq (by simp [g,hV,hn])
  · simp [g,hV]

theorem risk_of_tests {δ : ℝ} {E : OpenProfileEvent W ℓ} (i : Site W ℓ) (B : ℝ≥0∞)
    (h : ∀ f : ℂ → ℝ≥0∞, Measurable f → (∀ z,z∉bulk δ → f z=0) →
      (∫⁻ z,risk i E z * f z) ≤ B * ∫⁻ z, f z) :
    ∀ᵐ z : ℂ ∂volume, z ∈ bulk δ → risk i E z ≤ B := by
  let S := bulk δ
  have hS : MeasurableSet S := measurableSet_le (continuous_norm.pow 2).measurable measurable_const
  have hm : S.indicator (risk i E) ≤ᵐ[(volume : Measure ℂ)] S.indicator (fun _ ↦ B) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((measurable_risk i E).indicator hS)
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
theorem transfer {δ : ℝ} (hδ : 0 < δ) (K : ℕ)
    (hn : 4≤k+1) (hs : ((k+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ)^2)
    (i : Site (m+2) (k+1)) {E : OpenProfileEvent (m+2) (k+1)}
    (hE : E.Compatible)
    (hT : E.Tail (δ/2) i (ENNReal.ofReal (((m+2:ℕ):ℝ)^(-((K:ℝ)+11)))))
    (z : ℂ) (hz : z ∈ bulk δ) :
    risk i E z ≤ ENNReal.ofReal (12/((m+2:ℕ):ℝ)^K) := by
  have hwp : 0 < m+2 := by omega
  apply risk_everywhere hwp i E (δ:=δ/2) _ z (lt_of_le_of_lt hz (by linarith))
  apply risk_of_tests i
  intro f hf hf₀
  have hSupp (z : ℂ) (hz : 1<‖z‖) : f z=0 := by
    apply hf₀
    intro hh
    change ‖z‖^2 ≤ 1-δ/2 at hh
    nlinarith [sq_nonneg (‖z‖-1)]
  have hB := row_gamma hwp hn i E hf hSupp
  simp_rw [cancel_row hwp hn i E _ hf] at hB
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_congr_ae (ae_lineTest hwp hn i hE hf)] at hB
  have hT := count_le hn i ENNReal.ofReal_ne_top hT hf hf₀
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


end OpenProfileEvent


end NHBandPoisson.DirectionRing

