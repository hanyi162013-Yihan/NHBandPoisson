module

public import PeriodicBands.AreaLogarithmicReturn
public import PeriodicBands.ExtendedEmpiricalLog

/-! # C.11 with genuine extended logarithmic losses

The square-log hypothesis implies positivity almost everywhere and supplies
the real L2 moment. The conclusion is a Lebesgue integral of the extended
small-singular-value loss, with value infinity at a zero singular value.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

theorem extended_empirical_log_tail_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {M : ℕ} (hM : 0 < M)
    (s : Ω → ℕ → ℝ) (hs : ∀ j < M, Measurable (fun x => s x j))
    (hs0 : ∀ x, ∀ j < M, 0 ≤ s x j)
    (hFinite : (∫⁻ x, extendedEmpiricalNegativeLog M (s x) ^ 2 ∂μ) ≠ ⊤) (δ : ℝ) :
    (∫⁻ x, extendedEmpiricalNegativeLogTail M δ (s x) ∂μ) =
      ENNReal.ofReal (∫ x, empiricalNegativeLogTail M δ (s x) ∂μ) := by
  have hAe := finite_extended_square_log_ae_positive μ M s hs hs0 hFinite
  have hEq : (fun x => extendedEmpiricalNegativeLogTail M δ (s x)) =ᵐ[μ]
      (fun x => ENNReal.ofReal (empiricalNegativeLogTail M δ (s x))) := by
    filter_upwards [hAe] with x hx
    exact (empiricalNegativeLogTail_ofReal_eq_extended hM δ (s x) hx).symm
  rw [lintegral_congr_ae hEq]
  have hf2 := (finite_extended_square_log_integrable μ hM s hs hs0 hFinite).1
  have hfi := integrable_nonneg_of_integrable_square μ
    (empiricalNegativeLog_measurable M s hs).aestronglyMeasurable
    (fun x => empiricalNegativeLog_nonneg M (s x)) hf2
  have hti := hfi.mono_nonneg (empiricalNegativeLogTail_measurable M δ s hs).aestronglyMeasurable
    (ae_of_all μ (fun x => empiricalNegativeLogTail_nonneg M δ (s x)))
    (ae_of_all μ (fun x => empiricalNegativeLogTail_le M δ (s x)))
  exact (ofReal_integral_eq_lintegral_ofReal hti
    (ae_of_all μ (fun x => empiricalNegativeLogTail_nonneg M δ (s x)))).symm

theorem extended_area_logarithmic_return_of_spectral_bounds
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (M : ℕ → ℕ) (hM : ∀ n, 1 ≤ M n) (a d : ℕ)
    (s : (n : ℕ) → Ω n → ℕ → ℝ)
    (hs : ∀ n, ∀ j < M n, Measurable (fun x => s n x j))
    (hs0 : ∀ n, ∀ x, ∀ j < M n, 0 ≤ s n x j)
    (H : (n : ℕ) → Ω n → ℝ)
    (hH2 : ∀ n, Integrable (fun x => H n x ^ 2) (μ n))
    (E : (n : ℕ) → Set (Ω n)) (hE : ∀ n, MeasurableSet (E n))
    {K Q R V : ℝ} (hK : 1 ≤ K) (hQ0 : 0 ≤ Q) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (p : ℕ → ℝ) (hp : Tendsto p atTop (nhds 0))
    (hMass : ∀ n, (μ n).real Set.univ ≤ V)
    (hProb : ∀ n, (μ n).real (E n) ≤ p n)
    (hSquare : ∀ n, (∫⁻ x, extendedEmpiricalNegativeLog (M n) (s n x) ^ 2 ∂μ n) ≤ ENNReal.ofReal Q)
    (hMoment : ∀ n, (∫ x, H n x ^ 2 ∂μ n) ≤ R)
    (hH : ∀ n, ∀ x ∉ E n, 1 ≤ H n x)
    (hLeast : ∀ n, ∀ x ∉ E n, ∀ j < M n, 1 / (M n : ℝ) ^ a ≤ s n x j)
    (hQuant : ∀ n, ∀ x ∉ E n, ∀ j < M n, Real.sqrt (M n) ≤ (j : ℝ) →
      (1 / (K * H n x ^ d)) * ((j : ℝ) / M n) ^ d ≤ s n x j) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ᶠ n : ℕ in atTop,
          (∫⁻ x, extendedEmpiricalNegativeLogTail (M n) δ (s n x) ∂μ n) < ENNReal.ofReal ε := by
  have hFinite (n : ℕ) : (∫⁻ x, extendedEmpiricalNegativeLog (M n) (s n x) ^ 2 ∂μ n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hSquare n)
  have hBridge (n : ℕ) := finite_extended_square_log_integrable (μ n)
    (lt_of_lt_of_le Nat.zero_lt_one (hM n)) (s n) (hs n) (hs0 n) (hFinite n)
  have hRealSquare (n : ℕ) : (∫ x, empiricalNegativeLog (M n) (s n x) ^ 2 ∂μ n) ≤ Q := by
    rw [(hBridge n).2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSquare n)).trans_eq (ENNReal.toReal_ofReal hQ0)
  have hReturn := area_logarithmic_return_of_spectral_bounds μ M hM a d s hs H hH2 E hE
    hK hQ0 hR hV p hp hMass hProb (fun n => (hBridge n).1) hRealSquare hMoment hH hLeast hQuant
  intro ε hε
  obtain ⟨δ₀, hδ₀, hTail⟩ := hReturn ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hCut
  filter_upwards [hTail δ hδ hCut] with n hn
  rw [extended_empirical_log_tail_integral_eq (μ n) (lt_of_lt_of_le Nat.zero_lt_one (hM n))
    (s n) (hs n) (hs0 n) (hFinite n) δ]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hn

end PeriodicBands
