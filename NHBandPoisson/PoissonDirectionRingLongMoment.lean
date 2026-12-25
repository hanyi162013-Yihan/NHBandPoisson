module

public import NHBandPoisson.PoissonDirectionRingLongLikelihood
public import NHBandPoisson.PoissonDirectionRingLongEnergy

/-! On the good energy event the deleted-row likelihood absorbs the
angular tilt up to a fixed gap. The complementary event is exponentially
small and the pinned coordinate share is at most one. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson.DirectionRing

variable {W m n : ℕ}

theorem correction_factor (i : Site W n) (z : ℂ) (A : BandMatrix W n) :
    correction i z (pinnedRowCandidate A z i) =
      periodicColumnEnergy z (pinnedRowCandidate A z i) i.1 * (W * probeMatrixShare i z A) := by
  have hp := blockMass_pinnedRowCandidate_pos A z i
  have hn := hp.trans_le (blockMass_le_neighborhoodMass _ _)
  rw [correction,periodicColumnEnergy,probeMatrixShare,growingDensityPinShare,
    pinnedRowCandidate_at_pin,norm_one,one_pow,div_div_eq_mul_div]
  field_simp

theorem correction_le (i : Site W n) {z : ℂ} (hz : ‖z‖^2 ≤ 1) (A : BandMatrix W n) :
    correction i z (pinnedRowCandidate A z i) ≤ 3 * (W * probeMatrixShare i z A) := by
  have hp := blockMass_pinnedRowCandidate_pos A z i
  have hb := blockMass_le_neighborhoodMass (pinnedRowCandidate A z i) i.1
  have hs : 0 ≤ probeMatrixShare i z A := (growingDensityPinShare_pinned_mem_Ioc _ _ _).1.le
  rw [correction_factor]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [periodicColumnEnergy,div_le_iff₀ (hp.trans_le hb)]
  exact (mul_le_mul_of_nonneg_right (show 3*‖z‖^2 ≤ 3 by linarith) hp.le).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))

private theorem good_share (i : Site W n) (z : ℂ) (A : BandMatrix W n)
    {c d : ℝ} (hc : c ≤ 1) (hd : 0 < d) :
    ENNReal.ofReal (Real.exp (min d (c/2)*W*probeMatrixShare i z A)) ≤
      shareLikelihood i (1-c/2) z A +
      (event i c z).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (d*W))) A := by
  have hu : probeMatrixShare i z A ∈ Ioc 0 1 := growingDensityPinShare_pinned_mem_Ioc _ _ _
  have hs : 0 ≤ W * probeMatrixShare i z A := mul_nonneg (Nat.cast_nonneg _) hu.1.le
  by_cases h : A ∈ event i c z
  · rw [indicator_of_mem h]
    refine le_trans ?_ le_add_self
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans
      (by rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hu.2)
  rw [indicator_of_notMem h,add_zero,shareLikelihood,correction_factor]
  have he : periodicColumnEnergy z (pinnedRowCandidate A z i) i.1 ≤ 1-c :=
    le_of_not_gt fun h' ↦ h (periodicColumnEnergy_violation z _ hc i.1 h')
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,mul_assoc,mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) hs

theorem share_exponential (hn : 4 ≤ n) (i : Site (m+2) n) (z : ℂ) {c d : ℝ}
    (hc : c ∈ Ioc (0:ℝ) 1) (hd : 0 < d) (hw : 8/c ≤ ((m+2:ℕ):ℝ))
    (h : risk i c z ≤ ENNReal.ofReal (Real.exp (-d*(m+2:ℕ)))) :
    (∫⁻ A, ENNReal.ofReal (Real.exp (min d (c/2) * (m+2:ℕ) * probeMatrixShare i z A))
      ∂matrixLaw (m+2) n) ≤ ENNReal.ofReal (2/(c/4)^2+1) := by
  have hGap : c/4*((m+2:ℕ):ℝ) ≤ (m:ℝ)-(1-c/2)*((m+2:ℕ):ℝ) := by
    have hw' := (div_le_iff₀ hc.1).mp hw
    push_cast at *
    linarith only [hw']
  have hm := shareMass_le hn i (by linarith only [hc.2]) (div_pos hc.1 (by norm_num)) hGap z
  refine (lintegral_mono fun A ↦ good_share i z A hc.2 hd).trans ?_
  rw [lintegral_add_left (measurable_shareLikelihood_fixed _ _ _),
    lintegral_indicator_const (measurableSet_event i c z),ENNReal.ofReal_add (by positivity)
    (by norm_num),ENNReal.ofReal_one]
  apply add_le_add hm
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← Real.exp_add,neg_mul,add_neg_cancel,
    Real.exp_zero,ENNReal.ofReal_one]

end NHBandPoisson.DirectionRing

namespace NHBandPoisson

open DirectionRing

/-- The scaled share of a pinned coordinate has a uniform positive
exponential moment on rings up to exponential length. -/
theorem direction_ring_share_moment {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ b > 0, ∃ C > 0, ∃ a > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n,
      (∫⁻ A, ENNReal.ofReal (Real.exp (a*W*probeMatrixShare i z A)) ∂matrixLaw W n) ≤
        ENNReal.ofReal C := by
  obtain ⟨c,hc,d,hd,h⟩ := long_risk hδ hδ'
  refine ⟨d,hd,2/(c/4)^2+1,by positivity,min d (c/2),lt_min hd (half_pos hc.1),?_⟩
  filter_upwards [h,eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (8/c))]
    with W hW hw hw' n hn hn' z hz i
  obtain ⟨m,rfl⟩ : ∃ m, W=m+2 := ⟨W-2,by omega⟩
  exact share_exponential hn i z hc hd hw' (hW n hn hn' z hz i)

theorem direction_ring_share_tail {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ b > 0, ∃ C > 0, ∃ a > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, 4 ≤ n → (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ t : ℝ,
      matrixLaw W n {A | t < W * probeMatrixShare i z A} ≤
        ENNReal.ofReal (C * Real.exp (-a*t)) := by
  obtain ⟨b,hb,C,hC,a,ha,h⟩ := direction_ring_share_moment hδ hδ'
  refine ⟨b,hb,C,hC,a,ha,?_⟩
  filter_upwards [h] with W hW n hn hn' z hz i t
  have hf := ((measurable_probeMatrixShare i z).const_mul (a*W)).exp.ennreal_ofReal
  have hp : ENNReal.ofReal (Real.exp (a*t)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply (ENNReal.mul_le_mul_iff_right hp ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity),mul_left_comm,← Real.exp_add,neg_mul,
    add_neg_cancel,Real.exp_zero,mul_one]
  refine le_trans ?_ ((mul_meas_ge_le_lintegral hf (ENNReal.ofReal (Real.exp (a*t)))).trans (hW n hn hn' z hz i))
  apply mul_le_mul' le_rfl
  apply measure_mono
  intro A hA
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hA) ha.le

end NHBandPoisson
