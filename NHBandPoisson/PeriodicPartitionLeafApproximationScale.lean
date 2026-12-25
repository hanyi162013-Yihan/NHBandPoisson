module

public import NHBandPoisson.PeriodicCutEigenvectorEntryLimit

/-! The polynomial thresholds used for the comparison between an
eigenvector's dominant piece and the spectrum of that cut path. -/

@[expose] public section

open MeasureTheory Metric Filter Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_bulkMeanDensityLimit_le_const {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (W L : ℕ→ℕ) (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0)) :
    ∃ C>0,∀ᶠ n in atTop,∀ z∈bulk δ,bulkMeanDensityLimit (W n) z≤C := by
  obtain ⟨C,hC,hDen⟩ := exists_eventually_cutPair_density_upper hδ hδ' W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale)
  have hClose := poisson_finiteRingDensity_tendstoUniformlyOn hδ hδ' W L hW hL hN hScale 1 zero_lt_one
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hDen,hClose] with n h₁ h₂
  intro z hz
  have hBulk : z∈bulk (δ/2) := by
    change ‖z‖^2≤1-δ at hz
    change ‖z‖^2≤1-δ/2
    linarith
  have hBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h₁ z hBulk).1
  rw [ENNReal.toReal_ofReal hC] at hBound
  have hNear := (abs_lt.mp (h₂ z hz)).1
  linarith

theorem threshold_le_fractionalDiskConstant {p η s N : ℝ} (hp : 0<p) (hη : 0<η)
    (hs : 0<s) (hsN : s≤N) (hBig : 1/(3*Real.pi*η^2/8)≤N) :
    N^19≤(3*Real.pi*(η/s)^2/8)*(N^(11/p))^(2*p) := by
  let a := 3*Real.pi*η^2/8
  have hN : 0<N := hs.trans_le hsN
  have ha : 0<a := by dsimp [a]; positivity
  have haN : 1≤a*N := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp hBig
  have hPower : (N^(11/p))^(2*p)=N^22 := by
    rw [← Real.rpow_mul hN.le,show 11/p*(2*p)=(22:ℝ) by field_simp; ring,
      show (22:ℝ)=(22:ℕ) by norm_num,Real.rpow_natCast]
  have hRad : η/N≤η/s := div_le_div_of_nonneg_left hη.le hs hsN
  calc
    _≤(a*N)*N^19 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right haN (pow_nonneg hN.le 19)
    _=(3*Real.pi*(η/N)^2/8)*N^22 := by dsimp [a]; field_simp
    _≤_ := by
      rw [hPower]
      gcongr

theorem leafResidual_polynomial_scale {N H p : ℝ} (hN : 2≤N) (hH₀ : 0≤H) (hH : H≤N) :
    H*(H*(N^(11/p)*(N*(N^2*N^(-(6+11/p))))))^2<1/2 := by
  have hN₀ : 0<N := lt_of_lt_of_le (by norm_num) hN
  have hP : N^(11/p)*(N*(N^2*N^(-(6+11/p))))=N^(-3:ℝ) := by
    calc
      _=N^(11/p)*(N^(1:ℝ)*(N^(2:ℝ)*N^(-(6+11/p)))) := by rw [Real.rpow_one,Real.rpow_two]
      _=_ := by rw [← Real.rpow_add hN₀,← Real.rpow_add hN₀,← Real.rpow_add hN₀]; congr 1; ring
  rw [hP,Real.rpow_neg hN₀.le]
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _≤N*(N*(N^3)⁻¹)^2 := by gcongr
    _=(N^3)⁻¹ := by field_simp
    _≤((2:ℝ)^3)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hN 3)
    _<_ := by norm_num

theorem ball_unfolded_subset_preimage_closedBall {s R η : ℝ} (hs : 0<s) {z w : ℂ}
    (hw : (s:ℂ)*(w-z)∈ball (0:ℂ) R) :
    ball w (η/s)⊆(fun v : ℂ ↦ (s:ℂ)*(v-z)) ⁻¹' closedBall (0:ℂ) (R+η) := by
  intro v hv
  have hW : ‖(s:ℂ)*(w-z)‖<R := by simpa only [mem_ball,dist_zero_right] using hw
  have hV : ‖v-w‖<η/s := by simpa only [mem_ball,dist_eq_norm] using hv
  have hMove : ‖(s:ℂ)*(v-w)‖<η := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
    exact (lt_div_iff₀ hs).mp hV
  change (s:ℂ)*(v-z)∈closedBall (0:ℂ) (R+η)
  rw [mem_closedBall,dist_zero_right,
    show (s:ℂ)*(v-z)=(s:ℂ)*(w-z)+(s:ℂ)*(v-w) by ring]
  exact (norm_add_le _ _).trans (add_lt_add hW hMove).le

end NHBandPoisson
