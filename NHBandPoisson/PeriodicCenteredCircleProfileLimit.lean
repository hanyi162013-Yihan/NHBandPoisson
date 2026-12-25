module

public import NHBandPoisson.PeriodicCircleBlockProfile
public import NHBandPoisson.SingleCutScale

/-! The normalized circular block profile collapses to a Dirac mass
when a selected bulk eigenline is centered at a maximizing block. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

theorem tendsto_real_centeredSelectedCircleProfile_far_in_bulk (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (left : Bool) (select : ∀ n, BandMatrix (W n) (L n) → Fin (Fintype.card (Site (W n) (L n))))
    (hSelect : ∀ n, Measurable (select n)) {η : ℝ} (hη : 0 < η) :
    let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    Tendsto (fun n ↦ (centeredSelectedEigenlineLaw left (select n)).real {A |
      orderedEigenvalues (if left then Aᴴ else A) (select n A) ∈ bulk δ ∧
        η < dist (periodicSelectedCircleProfileMark left (select n) A) circleZeroProfileMark}) atTop (𝓝 0) := by
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  obtain ⟨C, hC, a, ha, N₀, hBounds⟩ :=
    centeredSelectedEigenlineLaw_localized δ hδ hδ' 1 1 zero_lt_one zero_lt_one
  let N n := W n * L n
  let r n := poissonCollarBlocks a (W n) (N n)
  let t n := (N n : ℝ)^(-(1 : ℝ))
  have hRad : Tendsto (fun n ↦ (r n : ℝ) / (L n : ℝ)) atTop (𝓝 0) :=
    (poissonCollarBlocks_singleCut_scale ha W L hW hL hN
      (singleCutBandwidthScale_of_poisson hN hScale)).2.1
  have hInv : Tendsto (fun n ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hSum : Tendsto (fun n ↦ (r n : ℝ) / (L n : ℝ) + (N n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_add] using hRad.add hInv
  have hErr : Tendsto (fun n ↦ C * (N n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hErr
  filter_upwards [hN.eventually_ge_atTop N₀, (tendsto_order.mp hSum).2 _ (sq_pos_of_pos hη)] with n hn hR
  let μ := centeredSelectedEigenlineLaw left (select n)
  let B := {A : BandMatrix (W n) (L n) | ¬ CenteredEigenlineLocalized δ (r n) (t n) left (select n A) A}
  have hLe : μ B ≤ ENNReal.ofReal (C * (N n : ℝ)⁻¹) := by
    rw [← Real.rpow_neg_one]
    exact hBounds (W n) (L n) (hW n) (hL n) hn left (select n) (hSelect n)
  have hPosN : 0 < (N n : ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (NeZero.pos (L n))
  have hE : (N n : ℝ) * (t n)^2 = (N n : ℝ)⁻¹ := by
    dsimp [t]
    rw [Real.rpow_neg_one]
    field_simp
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans hLe)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  intro A hA hLocal
  obtain ⟨v, hv, _, hP, _, _, hBall⟩ := hLocal hA.1
  apply (not_lt_of_ge ?_) hA.2
  rw [periodicSelectedCircleProfileMark_eq_of_projector left (select n) A hv hP]
  apply dist_circleBlockProfileMark_zero_le_of_ballMass v hv (r n) hη.le hBall
  change (r n : ℝ) / (L n : ℝ) + (N n : ℝ) * (t n)^2 ≤ η^2
  rw [hE]
  exact hR.le

end NHBandPoisson
