module

public import NHBandPoisson.PoissonRatioSharp

/-! Logarithmic form of the sharp Section 4.1 estimate. The two endpoints
of the tilt interval are included in the uniform limit. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology

variable {W n : ℕ} {δ : ℝ}


def poissonColumnLogMGF (i : Site W n) (j : Fin n) (z : ℂ) (p : ℝ) : ℝ :=
  Real.log (∫ X, Real.exp (-p * openColumnLogRatio i j z X) ∂openMatrixLaw W n)

theorem poisson_ratio_log_mgf_bound (hδ : 0 < δ) (hδ' : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ p : ℝ, |p| ≤ 1 →
    let τ := poissonColumnTime i j z
    |poissonColumnLogMGF i j z p - τ*((p^2-p)/2)| ≤ τ*ε + C := by
  obtain ⟨D,hD,hm⟩ := poisson_ratio_sharp_mgf hδ hδ' ε hε
  refine ⟨D + Real.log 2,by positivity,?_⟩
  filter_upwards [hm] with W hW n hn hn' z hz i j p hp
  intro τ
  let M := ∫ X, Real.exp (-p * openColumnLogRatio i j z X) ∂openMatrixLaw W n
  obtain ⟨_,hl,hu⟩ := hW n hn hn' z hz i j p hp
  have hm₀ : 0 < M := lt_of_lt_of_le (by positivity) hl
  have hl' := Real.log_le_log (by positivity) hl
  have hu' := Real.log_le_log hm₀ hu
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hl'
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hu'
  unfold poissonColumnLogMGF
  unfold M at hu'
  unfold τ
  exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hu']⟩

/-- Two thresholds suffice, one on W and one on the distance in units
of W. They are independent of the positions, the bulk point and the tilt. -/
theorem poisson_ratio_log_mgf_threshold (hδ : 0 < δ) (hδ' : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
    ∀ i : Site W n, ∀ j : Fin n, R ≤ (openBlockDistance i.1 j:ℝ) / W →
    ∀ z ∈ bulk δ, ∀ p : ℝ, |p| ≤ 1 →
    |poissonColumnLogMGF i j z p / poissonColumnTime i j z - (p^2-p)/2| < ε := by
  obtain ⟨C,hC,h⟩ := poisson_ratio_log_mgf_bound hδ hδ' (half_pos hε)
  refine ⟨C/(ε/2)+1,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw n hn hn' i j hd z hz p hp
  let τ := poissonColumnTime i j z
  obtain ⟨hs,_,hs'⟩ := probeRatioScale_bounds (by positivity : (0:ℝ)<W) hδ
    (show ‖z‖^2 ∈ Icc 0 (1-δ) from ⟨sq_nonneg _,hz⟩)
  have hr : C/(ε/2)<τ := (lt_add_one _).trans_le (hd.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs hs'))
  have ht : 0 < τ := lt_trans (by positivity) hr
  have hc := (div_lt_iff₀ (half_pos hε)).mp hr
  let M := poissonColumnLogMGF i j z p
  let a := (p^2-p)/2
  change |M/τ-a| < ε
  rw [show M/τ-a = (M-τ*a)/τ by field_simp, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
  exact lt_of_le_of_lt (hW n hn hn' z hz i j p hp) (by change τ*(ε/2)+C < ε*τ; linarith)

variable {α : Type*} {l : Filter α} {w m : α → ℕ}

/-- The normalized log moment converges uniformly over the whole bulk
and all |p| ≤ 1. The separation tends to infinity in units of W. -/
theorem poisson_ratio_log_mgf_uniform (hδ : 0 < δ) (hδ' : δ < 1)
    (i : ∀ k, Site (w k) (m k)) (j : ∀ k, Fin (m k))
    (hw : Tendsto w l atTop) (hm : ∀ᶠ k in l, 2 ≤ m k ∧ m k ≤ (w k)^2)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(w k)) l atTop) :
    TendstoUniformlyOn (fun k (v : ℂ × ℝ) ↦
      poissonColumnLogMGF (i k) (j k) v.1 v.2 / poissonColumnTime (i k) (j k) v.1)
      (fun v ↦ (v.2^2-v.2)/2) l (bulk δ ×ˢ Icc (-1:ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨R,_,h⟩ := poisson_ratio_log_mgf_threshold hδ hδ' hε
  filter_upwards [hw.eventually h,hm,hd.eventually_ge_atTop R] with k hk hn hR v hv
  rw [dist_comm,Real.dist_eq]
  exact hk _ hn.1 hn.2 (i k) (j k) hR v.1 hv.1 v.2 (abs_le.mpr hv.2)

end NHBandPoisson

