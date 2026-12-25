module

public import PeriodicBands.WeakTailMoment
public import PeriodicBands.FractionalTailPower

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

/-- The actual independent-minimum converse in equation (3.9). -/
theorem integrable_independent_minimum_gives_fractional_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (hMin : (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) < ⊤) :
    HasSomeNearZeroMoment μ := by
  let M := (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)).toReal
  let a : ℝ := 1 / (n + 1 : ℕ)
  have hk : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have ha : 0 < a := div_pos zero_lt_one hk
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hNoAtom : μ {0} = 0 := finite_independent_minimum_no_atom μ n hMin
  have hFinite : ∀ᵐ x ∂μ, nearZeroLoss x ≠ ⊤ := by
    apply ae_iff.mpr
    simpa [nearZeroLoss_eq_top_iff] using hNoAtom
  let f : ℝ → ℝ := fun x => (nearZeroLoss x).toReal
  have hf : Measurable f := nearZeroLoss_measurable.ennreal_toReal
  have hTailEq (t : ℝ) : μ {x | t ≤ f x} = nearZeroTail μ t := by
    apply measure_congr
    filter_upwards [hFinite] with x hx
    change (t ≤ (nearZeroLoss x).toReal) = (ENNReal.ofReal t ≤ nearZeroLoss x)
    exact propext (ENNReal.ofReal_le_iff_le_toReal hx).symm
  have hTailBound (t : ℝ) (ht : 0 < t) :
      (nearZeroTail μ t).toReal ≤ M ^ a * t ^ (-a) := by
    have hMarkov := mul_meas_ge_le_lintegral₀ (independentMinimumLoss_measurable n).aemeasurable
      (μ := Measure.pi (fun _ : Fin (n + 1) => μ)) (ENNReal.ofReal t)
    rw [independentMinimumLoss_tail] at hMarkov
    have hReal := ENNReal.toReal_mono hMin.ne hMarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_pow] at hReal
    have hPow : (nearZeroTail μ t).toReal ^ (n + 1) ≤ M / t := by
      apply (le_div_iff₀ ht).mpr
      simpa only [mul_comm] using hReal
    have hRoot := Real.rpow_le_rpow (pow_nonneg ENNReal.toReal_nonneg (n + 1)) hPow ha.le
    have hCancel : ((nearZeroTail μ t).toReal ^ (n + 1)) ^ a = (nearZeroTail μ t).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      have hkCancel : (n + 1 : ℕ) * a = (1 : ℝ) := by dsimp [a]; field_simp
      rw [hkCancel, Real.rpow_one]
    rw [hCancel, Real.div_rpow hM ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le] at hRoot
    exact hRoot
  have hTail (t : ℝ) (ht : 1 ≤ t) :
      μ {x | t ≤ f x} ≤ ENNReal.ofReal (M ^ a * t ^ (-a)) := by
    rw [hTailEq]
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hM a) (Real.rpow_nonneg (by linarith : 0 ≤ t) _))]
    exact hTailBound t (by linarith)
  have hb : 0 < a / 2 := by positivity
  have hba : a / 2 < a := by linarith
  have hRealMoment := fractional_moment_of_real_polynomial_tail μ f hf
    (fun _ => ENNReal.toReal_nonneg) hb hba (Real.rpow_nonneg hM a) hTail
  have hPowAE : (fun x => ENNReal.ofReal (f x ^ (a / 2))) =ᵐ[μ]
      (fun x => nearZeroLoss x ^ (a / 2)) := by
    filter_upwards [hFinite] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb.le,
      ENNReal.ofReal_toReal hx]
  refine ⟨a / 2, hb, ?_⟩
  unfold HasFiniteNearZeroMoment
  rw [← lintegral_congr_ae hPowAE]
  exact hRealMoment

theorem some_nearZero_moment_iff_integrable_independent_minimum
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasSomeNearZeroMoment μ ↔ ∃ n : ℕ,
      (∫⁻ x, independentMinimumLoss n x ∂Measure.pi (fun _ : Fin (n + 1) => μ)) < ⊤ :=
  ⟨fractional_moment_gives_integrable_independent_minimum μ,
    fun ⟨n, hn⟩ => integrable_independent_minimum_gives_fractional_moment μ n hn⟩

end PeriodicBands
