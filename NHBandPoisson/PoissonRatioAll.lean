module

public import NHBandPoisson.PoissonRatioExpectation
public import NHBandPoisson.PoissonPrefactorAll

/-! The full moment conclusion (4.4), for all 2 ≤ n ≤ W² and all
locations of the two blocks. One good set controls every tilt |p| ≤ 1.
In particular, the three-quarter moment also holds away from the ends. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem probeRatioGoodSet_all {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D > 0, ∃ W₀ : ℕ, ∀ k n : ℕ, W₀ ≤ k+2 → 0 < n → n+1 ≤ (k+2)^2 →
    ∀ q ∈ Icc (0:ℝ) (1-δ), ∀ r j : Fin (n+1),
    ∀ p : ℝ, |p| ≤ 1 → ProbeRatioGoodSet k r j q p D := by
  obtain ⟨C,hC,N,hN⟩ := poisson_ratio_prefactor_all δ hδ hδ'
  obtain ⟨M,hM⟩ := eventually_probeIncrementScale δ
  let D := max C ((2/δ) * (probeEnergyBase δ + probeEnergyCube δ))
  have hCD : C ≤ D := le_max_left _ _
  obtain ⟨R,hR⟩ := probeRatio_width hδ D
  refine ⟨D,hC.trans_le hCD,max 45 (max R (max M N)),?_⟩
  intro k n hw hn hn' q hq r j p hp
  have hwide := (hR (k+2) (by omega)).2.1
  refine ⟨_,(isClosed_probeScoreSet (k+2) r q).measurableSet,
    probeTiltTest_half_mass k (by omega) hn r j hδ hq hwide hp,?_⟩
  rintro y ⟨u,hu,hy⟩
  obtain ⟨hW,he,hg,hg'⟩ := hM (k+2) (by omega)
  apply probeRatioSlopes_of_prefactor k r j hCD _
    (hN k n (by omega) hn hn' q hq r j u hu y hy p hp)
  have he' := probePotentialSlope_of_score hW hn hn' he hg hδ hq hp hu hg'
    (show (2/δ) * (probeEnergyBase δ + probeEnergyCube δ) ≤ D from le_max_right _ _) r j hy
  simpa only [Nat.cast_add,Nat.cast_ofNat] using he'

/-- Moment generating function prior to specializing the exponent.
The bound retains the bracket (p−p²)/2 − |p|/32 and the cubic remainder. -/
theorem poisson_column_ratio_gain {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ p : ℝ, |p| ≤ 1 →
    let F := fun X ↦ Real.exp (-p * openColumnLogRatio i j z X)
    Integrable F (openMatrixLaw W n) ∧
      (∫ X, F X ∂openMatrixLaw W n) ≤
        2 * Real.exp (-probeRatioGain W (‖z‖^2) p D (openBlockDistance i.1 j)) := by
  obtain ⟨D,hD,N,hN⟩ := probeRatioGoodSet_all hδ hδ'
  obtain ⟨M,hM⟩ := probeRatio_width hδ D
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N] with W hw hN₀ n hn hn' z hz i j p hp
  obtain ⟨h₂,hwide,_⟩ := hM W hw
  obtain ⟨k,rfl⟩ : ∃ k,W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l,n = l+1 := ⟨n-1,by omega⟩
  rcases i with ⟨r,a⟩
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hg := hN k l hN₀ (by omega) hn' _ hq r j p hp
  push_cast at hwide
  exact openColumnLogRatio_integral (by omega) (r,a) j z p (by positivity)
    (by push_cast; exact probeTiltTest_mean k r j a z hδ hq hwide hg)

/-- Equation (4.4). Forward moments include p = 1/2 and p = 3/4,
with decay rate 1/32. There is no distance restriction on the inverse
moment, and both inequalities use the same constant. -/
theorem poisson_equation_4_4 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n,
    let d : ℝ := openBlockDistance i.1 j
    let S := openColumnLogRatio i j z
    let μ := openMatrixLaw W n
    (∀ p ∈ Icc (1/4:ℝ) (3/4), Integrable (fun X ↦ Real.exp (-p*S X)) μ ∧
      (∫ X, Real.exp (-p*S X) ∂μ) ≤ C * Real.exp (-d/(32*W))) ∧
    Integrable (fun X ↦ Real.exp (S X/2)) μ ∧
      (∫ X, Real.exp (S X/2) ∂μ) ≤ C * Real.exp (C*d/W) := by
  obtain ⟨D,hD,h⟩ := poisson_column_ratio_gain hδ hδ'
  let C := max (2*Real.exp (2*D)) (1+1/δ)
  have hC : 2*Real.exp (2*D) ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hC,?_⟩
  filter_upwards [h,eventually_probeRatioRemainder D,eventually_ge_atTop 1] with W hW hε hw n hn hn' z hz i j
  intro d S μ
  have hw' : 0 < (W:ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hq : ‖z‖^2 ∈ Icc 0 (1-δ) := ⟨sq_nonneg _,hz⟩
  have hm := hW n hn hn' z hz i j
  constructor
  · intro p hp
    obtain ⟨hI,hB⟩ := hm p (abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩)
    refine ⟨hI,hB.trans ((probeRatioGain_interval hw' hδ hq hd hp hε).trans ?_)⟩
    rw [show -((1/32)/W)*d = -d/(32*W) by ring]
    exact mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
  · have he (s : ℝ) : -(-1/2)*s = s/2 := by ring
    have hh := hm (-1/2) (by norm_num)
    dsimp only at hh
    simp_rw [he] at hh
    refine ⟨hh.1,hh.2.trans ((probeRatioGain_inverse_all hw' hδ hq hd hε).trans ?_)⟩
    rw [mul_div_assoc]
    exact mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (div_nonneg hd hw'.le))) (Real.exp_nonneg _) (by unfold C; positivity)


end NHBandPoisson

