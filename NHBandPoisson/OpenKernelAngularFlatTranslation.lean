module

public import NHBandPoisson.KernelPrefactorFlatTranslation
public import NHBandPoisson.OpenKernelAngularPrefactor

/-! Uniform directional estimates for each omitted-row angle give
the same bulk drift after the angular average. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NHBandPoisson

theorem kernelReferenceAngularAverage_flatTranslation (δ ε : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), R ≤ 1 / 2 ∧ ∃ C ≥ (0 : ℝ), ∃ W₀ : ℕ,
      ∀ k ≥ W₀, ∀ (z : ℂ), ‖z‖ ^ 2 ≤ 1 - δ →
      ∀ (m : ℕ) (y : Fin (m + 1) → ℝ), (∀ i, |y i| ≤ R) →
      ∀ u ≥ (0 : ℝ), ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      |Real.log (kernelReferenceAngularAverage k z (fun i ↦ y i + t) u) -
        Real.log (kernelReferenceAngularAverage k z (fun i ↦ y i + s) u) -
        (((m + 1 : ℕ) : ℝ) / 2) * (t - s)| ≤
        (ε * ((m + 1 : ℕ) : ℝ) + C) * |t - s| := by
  obtain ⟨R, hR, hR₁, C, hC, W₀, hTrans⟩ := kernelReferencePrefactor_flatTranslation δ ε hδ hδ' hε
  refine ⟨R, hR, hR₁, C, hC, W₀, ?_⟩
  intro k hW z hz m y hy u hu s hs t ht
  let W : ℝ := (k + 2 : ℕ)
  let M : ℝ := (m + 1 : ℕ)
  let a (v : ℝ) := kernelReferenceAngularAverage k z (fun i ↦ y i + v) u
  let F (v θ : ℝ) := Real.exp (u * W * θ) *
    kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z (fun i ↦ y i + v) θ
  have hA (v : ℝ) : 0 < a v := kernelReferenceAngularAverage_pos _ _ _ hu
  have hI (v : ℝ) : Integrable (F v) (kernelThetaLaw (k + 1)) :=
    integrable_kernelTheta_boundedContinuous (k + 1)
      ((show Continuous (fun θ : ℝ ↦ Real.exp (u * W * θ)) from by fun_prop).mul
        (continuous_kernelReferencePrefactor_angle (Nat.zero_lt_succ k) z _))
  have hUp (s t : ℝ) (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
      Real.log (a t) - Real.log (a s) - (M / 2) * (t - s) ≤ (ε * M + C) * |t - s| := by
    let b := (M / 2) * (t - s) + (ε * M + C) * |t - s|
    have hMul : a t ≤ Real.exp b * a s := by
      unfold a
      rw [kernelReferenceAngularAverage_eq_integral, kernelReferenceAngularAverage_eq_integral]
      change (∫ θ, F t θ ∂kernelThetaLaw (k + 1)) ≤ Real.exp b * ∫ θ, F s θ ∂kernelThetaLaw (k + 1)
      rw [← integral_const_mul]
      apply integral_mono_ae (hI t) ((hI s).const_mul _)
      filter_upwards [ae_kernelThetaLaw_bounds (k + 1)] with θ hθ
      let P (v : ℝ) := kernelReferencePrefactor (k + 1) (Nat.zero_lt_succ k) z (fun i ↦ y i + v) θ
      have hP (v : ℝ) : 0 < P v := kernelReferencePrefactor_pos (Nat.zero_lt_succ k) z _ θ hθ.1 hθ.2
      have h := hTrans (k + 1) (by omega) (Nat.zero_lt_succ k) z hz m y hy θ hθ s hs t ht
      change |Real.log (P t) - Real.log (P s) - (M / 2) * (t - s)| ≤ (ε * M + C) * |t - s| at h
      have hLog : Real.log (P t) ≤ b + Real.log (P s) := by
        have hh := (le_abs_self _).trans h
        unfold b
        linarith only [hh]
      have hExp := Real.exp_le_exp.mpr hLog
      rw [Real.exp_log (hP t), Real.exp_add, Real.exp_log (hP s)] at hExp
      change Real.exp (u * W * θ) * P t ≤ Real.exp b * (Real.exp (u * W * θ) * P s)
      exact (mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le).trans_eq (by ring)
    have hLog := Real.log_le_log (hA t) hMul
    rw [Real.log_mul (Real.exp_ne_zero _) (hA s).ne', Real.log_exp] at hLog
    unfold b at hLog
    linarith only [hLog]
  have hA' := hUp s t hs ht
  have hB' := hUp t s ht hs
  rw [abs_sub_comm s t] at hB'
  apply abs_le.mpr
  exact ⟨by linarith only [hB'], hA'⟩

theorem abs_log_kernelReferenceAngularAverage_clippedRate_sub_le {n k : ℕ} (hk : 100 ≤ k)
    (z : ℂ) (y : Fin n → ℝ) (u v : ℝ) :
    |Real.log (kernelReferenceAngularAverage k z y (openKernelClippedAngularRate u)) -
      Real.log (kernelReferenceAngularAverage k z y (openKernelClippedAngularRate v))| ≤
      76500 * |u - v| := by
  let c : ℝ := 1 / 50
  let d : ℝ := 24 / 25
  let U := openKernelClippedAngularRate u
  let V := openKernelClippedAngularRate v
  have hU : 0 ≤ U := le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)
  have hV : 0 ≤ V := le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)
  have hUd : U ≤ d := min_le_right _ _
  have hVd : V ≤ d := min_le_right _ _
  have hGap : c * ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) - d * ((k + 2 : ℕ) : ℝ) := by
    have hk' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold c d
    push_cast
    linarith only [hk']
  have hP (i j : Fin (k + 2)) : 0 < kernelReferenceBranchPrefactor i j z y :=
    mul_pos (openPathPrefactorMass_pos _) (kernelReferenceBranchSum_pos (by omega) i j z y)
  have h := abs_log_kernelThetaAffineMoment_sub_le k (hP 0 0)
    (hP 0 (kernelReferenceTransverseIndex (k + 1) (Nat.zero_lt_succ k))) (by norm_num [c]) hU hV hUd hVd hGap
  have hUV : |U - V| ≤ (3 / 10 : ℝ) * |u - v| := by
    have h' := abs_min_sub_min_le_max (kernelTerminalAngularRate (2 / 5) u) d
      (kernelTerminalAngularRate (2 / 5) v) d
    simp only [sub_self, abs_zero] at h'
    rw [max_eq_left (abs_nonneg (kernelTerminalAngularRate (2 / 5) u - kernelTerminalAngularRate (2 / 5) v))] at h'
    exact h'.trans (by simpa only [show (3 * (2 / 5) / 4 : ℝ) = 3 / 10 by norm_num] using
      abs_kernelTerminalAngularRate_sub_le (q := 2 / 5) (by norm_num) u v)
  exact h.trans ((mul_le_mul_of_nonneg_left hUV (by positivity [show 0 < c by norm_num [c]])).trans_eq
    (by norm_num [c]; ring))

theorem openKernelClippedLogPrefactor_flatTranslation (δ ε : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) :
    ∃ R > (0 : ℝ), R ≤ 1 / 2 ∧ ∃ C ≥ (0 : ℝ), ∃ W₀ : ℕ,
      ∀ k ≥ W₀, ∀ (z : ℂ), ‖z‖ ^ 2 ≤ 1 - δ →
      ∀ (m : ℕ) (y : Fin (m + 1) → ℝ), (∀ i, |y i| ≤ R) →
      ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
      |openKernelClippedLogPrefactor k z (fun i ↦ y i + t) -
        openKernelClippedLogPrefactor k z (fun i ↦ y i + s) -
        (((m + 1 : ℕ) : ℝ) / 2) * (t - s)| ≤
        (ε * ((m + 1 : ℕ) : ℝ) + C) * |t - s| := by
  obtain ⟨R, hR, hR₁, C, hC, W₀, hTrans⟩ := kernelReferenceAngularAverage_flatTranslation δ ε hδ hδ' hε
  refine ⟨R, hR, hR₁, C + 76500, by positivity, max 100 W₀, ?_⟩
  intro k hW z hz m y hy s hs t ht
  let u := y (Fin.last m) + t
  let v := y (Fin.last m) + s
  let A (r a : ℝ) := Real.log (kernelReferenceAngularAverage k z (fun i ↦ y i + r) (openKernelClippedAngularRate a))
  let M : ℝ := (m + 1 : ℕ)
  have hu : 0 ≤ openKernelClippedAngularRate u :=
    le_min (kernelTerminalAngularRate_nonneg (by norm_num) _) (by norm_num)
  have hP := hTrans k ((le_max_right _ _).trans hW) z hz m y hy _ hu s hs t ht
  have hA := abs_log_kernelReferenceAngularAverage_clippedRate_sub_le ((le_max_left _ _).trans hW)
    z (fun i ↦ y i + s) u v
  have hUV : u - v = t - s := by unfold u v; ring
  rw [hUV] at hA
  change |A t u - A s v - (M / 2) * (t - s)| ≤ _
  rw [show A t u - A s v - (M / 2) * (t - s) =
    (A t u - A s u - (M / 2) * (t - s)) + (A s u - A s v) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hP hA)).trans_eq (by ring)

theorem tendsto_openKernelClippedLogPrefactor_flatTranslation_slope
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (m w : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) (hw : Tendsto w atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ^ 2 ≤ 1 - δ)
    (y : (n : ℕ) → Fin (m n + 1) → ℝ)
    (hy : ∀ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, |y n i| ≤ R)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hNe : ∀ᶠ n in atTop, h n ≠ 0) :
    Tendsto (fun n ↦ (openKernelClippedLogPrefactor (w n) (z n) (fun i ↦ y n i + h n) -
      openKernelClippedLogPrefactor (w n) (z n) (y n)) / (((m n + 1 : ℕ) : ℝ) * h n))
      atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR, hR', C, hC, W₀, hTrans⟩ :=
    openKernelClippedLogPrefactor_flatTranslation δ (ε / 2) hδ hδ' (half_pos hε)
  let M (n : ℕ) : ℝ := (m n + 1 : ℕ)
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_right (m n) 1) hm)
  have hCost : Tendsto (fun n ↦ C / M n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hM).const_mul C
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [div_eq_mul_inv]
    rfl
  filter_upwards [hw.eventually_ge_atTop W₀, hy R hR, hh.eventually (Ioo_mem_nhds (neg_neg_of_pos hR) hR),
    hNe, hCost.eventually (Iio_mem_nhds (half_pos hε))] with n hW hyn hn hnn hCostn
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨(neg_nonpos.mpr hR.le), hR.le⟩
  have hTerm := hTrans (w n) hW (z n) (hz n) (m n) (y n) hyn 0 h0 (h n) ⟨hn.1.le, hn.2.le⟩
  simp only [add_zero, sub_zero] at hTerm
  let D := openKernelClippedLogPrefactor (w n) (z n) (fun i ↦ y n i + h n) -
    openKernelClippedLogPrefactor (w n) (z n) (y n)
  have hMp : 0 < M n := by unfold M; positivity
  have hH : 0 < |h n| := abs_pos.mpr hnn
  change |D - (M n / 2) * h n| ≤ (ε / 2 * M n + C) * |h n| at hTerm
  rw [Real.dist_eq]
  change |D / (M n * h n) - 1 / 2| < ε
  have he : D / (M n * h n) - 1 / 2 = (D - M n / 2 * h n) / (M n * h n) := by
    field_simp [hMp.ne', hnn]
  rw [he, abs_div, abs_mul, abs_of_pos hMp]
  refine (div_le_div_of_nonneg_right hTerm (mul_nonneg hMp.le hH.le)).trans_lt ?_
  have hCoeff : ((ε / 2 * M n + C) * |h n|) / (M n * |h n|) = ε / 2 + C / M n := by
    field_simp [hMp.ne', hH.ne']
  rw [hCoeff]
  linarith only [hCostn]

end NHBandPoisson
