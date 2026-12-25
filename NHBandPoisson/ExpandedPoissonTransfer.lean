module

public import NHBandPoisson.ExpandedPoissonMarked

/-! Change of measure in (7.1) on the marked spectral sample. The estimates
are uniform over all events and all ordinary paths of sufficient length. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ}

theorem M_inverse_second (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) :
    (∫⁻ p, ((Γ z p)⁻¹)^2 ∂M j z) = ENNReal.ofReal Real.pi *
      ∫⁻ X, ((boxTotalSpectralMark OpenAdjacent X z)⁻¹)^2 ∂boxSigma (probeOpenSupport W n) z := by
  have hΓ : Measurable (fun X : BandMatrix W n ↦ boxTotalSpectralMark OpenAdjacent X z) :=
    Finset.measurable_fun_sum _ fun i _ ↦ measurable_probeRowWeight i z
  have hF : Measurable (fun X : BandMatrix W n ↦ ((boxTotalSpectralMark OpenAdjacent X z)⁻¹)^2) :=
    hΓ.inv.pow_const 2
  unfold Γ
  rw [← lintegral_map hF (measurable_fst (β:=Site W n)),M_projection hW hn,
    lintegral_smul_measure,smul_eq_mul]

theorem U_le_sqrt (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ)
    {D : ℝ≥0∞} (hD : (∫⁻ p, ((Γ z p)⁻¹)^2 ∂M j z) ≤ D) (E : Set (Marked W n)) :
    U j z E ≤ D^(1/2:ℝ) * (M j z E)^(1/2:ℝ) := by
  let : IsFiniteMeasure (M j z) := ⟨(M_univ hW hn j z).trans_lt ENNReal.one_lt_top⟩
  have hf : Measurable (fun p : Marked W n ↦ (Γ z p)⁻¹) := (measurable_Γ z).inv
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ((M j z).restrict E)
    Real.HolderConjugate.two_two hf.aemeasurable
    (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  have hp (t : ℝ≥0∞) : t^(2:ℝ) = t^2 := ENNReal.rpow_natCast _ 2
  rw [U,withDensity_apply',one_div]
  simp only [Pi.mul_apply,hp,mul_one,one_pow,setLIntegral_one,one_div] at h
  refine h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ 2⁻¹)) _)
  exact (setLIntegral_le_lintegral E _).trans hD

theorem U_large_Γ (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) (a : ℝ≥0∞) :
    U j z {p | a ≤ Γ z p} ≤ a⁻¹ := by
  have hs : MeasurableSet {p : Marked W n | a ≤ Γ z p} :=
    measurableSet_le measurable_const (measurable_Γ z)
  rw [U,withDensity_apply _ hs]
  refine le_trans (b:=∫⁻ _ in {p | a ≤ Γ z p}, a⁻¹ ∂M j z) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with p hp
    exact ENNReal.inv_le_inv.mpr hp
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right zero_le ((measure_mono (subset_univ _)).trans (M_univ hW hn j z))

/-- Pointwise (7.1). The event need not be measurable. -/
theorem equation_7_1 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ R : ℕ, 0 < R ∧ ∀ W n : ℕ, 0 < W → R ≤ n → ∀ z ∈ bulk δ,
      ∀ j : Site W n, M j z univ ≤ 1 ∧
        (∀ E : Set (Marked W n), U j z E ≤ ENNReal.ofReal C * (M j z E)^(1/2:ℝ)) ∧
        (∀ a : ℝ≥0∞, U j z {p | a ≤ Γ z p} ≤ a⁻¹) := by
  obtain ⟨D,hD,R,hR,h,_⟩ := poisson_proposition_6_1 hδ hδ'
  refine ⟨(Real.pi*D)^(1/2:ℝ),by positivity,R,hR,?_⟩
  intro W n hW hn z hz j
  have hn' := hR.trans_le hn
  refine ⟨M_univ hW hn' j z,?_,U_large_Γ hW hn' j z⟩
  intro E
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  apply U_le_sqrt hW hn'
  rw [M_inverse_second hW hn', ENNReal.ofReal_mul Real.pi_pos.le]
  have hz' : z ∈ bulk (δ/2) := by
    change ‖z‖^2 ≤ 1 - δ/2
    linarith [show ‖z‖^2 ≤ 1 - δ from hz]
  exact mul_le_mul_right (h W n hW (by rw [mul_comm R]; exact Nat.mul_le_mul_left _ hn) z hz').1 _

end NHBandPoisson.ExpandedPoisson
