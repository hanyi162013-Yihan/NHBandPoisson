module

public import NHBandPoisson.CrossoverCompactWickTruncation
public import NHBandPoisson.CrossoverFiniteRangeChannelWickCLT

/-! Removing the lag cutoff gives the centered Gaussian limit of
the compact cubic on unrestricted Gaussian increments. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "μ[" L "]" => Measure.pi (fun _ : Fin L×I ↦ gaussianReal 0 1)

set_option maxHeartbeats 6500000 in
theorem exists_crossoverCompactWickScore_frozen_sq_error (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    let x n := crossoverCompactWickScore (L := L n) H (crossoverScalarARWeight (q n) (L n)) (L n)
    let z m n := crossoverCompactWickScore (L := L n) H (crossoverScalarInfiniteARWeight q₀) m
    ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ m,∀ᶠ n in atTop,(∫ u : Fin (L n)×I→ℝ,(x n u-z m n u)^2 ∂μ[L n])≤e m := by
  intro X Z
  classical
  let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let b := 1-δ/2
  let Y m n := crossoverCompactWickScore (L := L n) H (w n) m
  obtain ⟨C,hC,hApprox⟩ := exists_integral_sq_crossoverCompactWickScore_truncate_le H hδ hδ'
  have hb : 0<b := by unfold b; linarith
  have hb' : b<1 := by unfold b; linarith
  have hw (j : ℕ) : Tendsto (fun n ↦ w n j) atTop (𝓝 (w₀ j)) :=
    tendsto_crossoverScalarARWeight hδ hδ' h₀ h₀' q hq hBulk L hL j
  let B (m : ℕ) := crossoverCompactWickTerms I (Finset.range m)
  let c (n : ℕ) := crossoverCompactWickCoefficient H (w n)
  let c₀ := crossoverCompactWickCoefficient H w₀
  have hc (u : CrossoverCompactWickTerm I) : Tendsto (fun n ↦ c n u) atTop (𝓝 (c₀ u)) := by
    change Tendsto (fun n ↦ crossoverCompactWickMatrixCoefficient H u.1*
      (w n u.2.1*w n u.2.2.1*w n u.2.2.2)) atTop
      (𝓝 (crossoverCompactWickMatrixCoefficient H u.1*(w₀ u.2.1*w₀ u.2.2.1*w₀ u.2.2.2)))
    exact (((hw u.2.1).mul (hw u.2.2.1)).mul (hw u.2.2.2)).const_mul _
  let E (m n : ℕ) := 18*(∑ u∈B m,|c n u-c₀ u|)^2
  have hE (m : ℕ) : Tendsto (E m) atTop (𝓝 0) := by
    have h := ((tendsto_finsetSum (B m) fun u _ ↦ ((hc u).sub_const (c₀ u)).abs).pow 2).const_mul (18:ℝ)
    simpa only [sub_self,abs_zero,Finset.sum_const_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h
  let e (m : ℕ) := 2*C*b^(2*m)+2*b^m
  have he : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb'
    have h' := ((h.pow 2).const_mul (2*C)).add (h.const_mul 2)
    simpa only [e,←pow_mul,Nat.mul_comm _ 2,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] using h'
  refine ⟨e,he,fun m ↦ ?_⟩
  filter_upwards [hBulk,hL.eventually_ge_atTop m,hL.eventually_gt_atTop 0,
    (hE m).eventually_lt_const (pow_pos hb m)] with n hB hLm hLn hEn
  have hXY : (∫ u,(X n u-Y m n u)^2 ∂μ[L n])≤C*b^(2*m) := hApprox hB.1 hB.2 hLn hLm
  have hYZ : (∫ u,(Y m n u-Z m n u)^2 ∂μ[L n])≤E m n := by
    have h (u : Fin (L n)×I→ℝ) : Y m n u-Z m n u =
        crossoverNormalizedChannelWickSumOn (B m) crossoverCompactWickLag crossoverCompactWickLabel
          (fun v ↦ c n v-c₀ v) Finset.univ u := by
      simp only [Y,Z,crossoverCompactWickScore,crossoverNormalizedChannelWickSumOn,B,c,c₀,
        w₀,w,sub_mul,Finset.sum_sub_distrib,mul_sub]
    simp_rw [h]
    have hn : (L n:ℝ)≠0 := Nat.cast_ne_zero.mpr hLn.ne'
    simpa only [E,Finset.card_univ,Fintype.card_fin,div_self hn,mul_one] using
      integral_sq_crossoverNormalizedChannelWickSumOn_le (L := L n) (B m) crossoverCompactWickLag
        crossoverCompactWickLabel (fun u ↦ c n u-c₀ u) Finset.univ
  have hX : MemLp (X n) 2 μ[L n] := memLp_crossoverCompactWickScore _ _ _
  have hY : MemLp (Y m n) 2 μ[L n] := memLp_crossoverCompactWickScore _ _ _
  have hZ : MemLp (Z m n) 2 μ[L n] := memLp_crossoverCompactWickScore _ _ _
  have hI := ((hX.sub hY).integrable_sq.const_mul (2:ℝ)).add
    ((hY.sub hZ).integrable_sq.const_mul (2:ℝ))
  calc
    _ ≤ ∫ u,2*(X n u-Y m n u)^2+2*(Y m n u-Z m n u)^2 ∂μ[L n] := by
      refine integral_mono (hX.sub hZ).integrable_sq hI (fun u ↦ ?_)
      change (X n u-Z m n u)^2≤2*(X n u-Y m n u)^2+2*(Y m n u-Z m n u)^2
      nlinarith only [sq_nonneg (X n u-2*Y m n u+Z m n u)]
    _ ≤ e m := by
      have hSum : (∫ u,2*(X n u-Y m n u)^2+2*(Y m n u-Z m n u)^2 ∂μ[L n]) =
          (∫ u,2*(X n u-Y m n u)^2 ∂μ[L n])+(∫ u,2*(Y m n u-Z m n u)^2 ∂μ[L n]) :=
        integral_add ((hX.sub hY).integrable_sq.const_mul (2:ℝ))
          ((hY.sub hZ).integrable_sq.const_mul (2:ℝ))
      rw [hSum,integral_const_mul,integral_const_mul]
      unfold e
      linarith only [hXY,hYZ,hEn]

set_option maxHeartbeats 5900000 in
theorem exists_gaussianLimit_and_secondMoment_crossoverCompactWickScore [Nonempty I] (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    ∃ σ : ℝ≥0, TendstoInDistribution
      (fun n ↦ crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n))
      atTop (id : ℝ→ℝ) (fun n ↦ μ[L n]) (gaussianReal 0 σ) ∧
    Tendsto (fun n ↦ ∫ x,(crossoverCompactWickScore H
      (crossoverScalarARWeight (q n) (L n)) (L n) x)^2 ∂μ[L n]) atTop (𝓝 (σ:ℝ)) := by
  classical
  let w₀ := crossoverScalarInfiniteARWeight q₀
  let X (n : ℕ) := crossoverCompactWickScore (L := L n) H (crossoverScalarARWeight (q n) (L n)) (L n)
  let Z (m n : ℕ) := crossoverCompactWickScore (L := L n) H w₀ m
  let D := 12/δ^2
  let M₀ := ∑ b : Fin 2 × (I × (I × I)),|crossoverCompactWickMatrixCoefficient H b|
  have hM₀ : 0≤M₀ := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hW (m : ℕ) : (∑ j∈Finset.range m,|w₀ j|)≤D := by
    have hw := tendsto_crossoverScalarARWeight hδ hδ' h₀ h₀' q hq hBulk L hL
    apply le_of_tendsto (tendsto_finsetSum _ fun j _ ↦ (hw j).abs)
    filter_upwards [hBulk,hL.eventually_ge_atTop m,hL.eventually_gt_atTop 0] with n hB hm hn
    have h := sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ' hB.2 hn (Nat.zero_le _)
    simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ ↦ abs_nonneg _)).trans h
  have hZ (m : ℕ) : ∃ σ : ℝ≥0,(σ:ℝ)≤18*(M₀*D^3)^2 ∧
      TendstoInDistribution (Z m) atTop (id : ℝ→ℝ) (fun n ↦ μ[L n]) (gaussianReal 0 σ) ∧
      Tendsto (fun n ↦ ∫ x,(Z m n x)^2 ∂μ[L n]) atTop (𝓝 (σ:ℝ)) := by
    let B := crossoverCompactWickTerms I (Finset.range m)
    let c := crossoverCompactWickCoefficient H w₀
    obtain ⟨v,hv,hCLT,hMoment⟩ := exists_gaussianLimit_and_secondMoment_crossoverFiniteRangeChannelWickSum
      m B crossoverCompactWickLag crossoverCompactWickLabel c
      (fun _ hb j ↦ crossoverCompactWickLag_le hb j)
    refine ⟨v,hv.trans ?_,?_⟩
    · unfold B c
      rw [sum_abs_crossoverCompactWickCoefficient]
      gcongr
      exact hW m
    · exact ⟨⟨fun n ↦ hCLT.forall_aemeasurable (L n),measurable_id.aemeasurable,hCLT.tendsto.comp hL⟩,
        hMoment.comp hL⟩
  choose v hv hCLT hMoment using hZ
  obtain ⟨e,he,hApprox⟩ := exists_crossoverCompactWickScore_frozen_sq_error H hδ hδ' h₀ h₀'
    q hq hBulk L hL
  obtain ⟨σ,_,hσ,hSecond⟩ := exists_gaussianLimit_and_secondMoment_of_L2_approximations (fun n ↦ μ[L n]) X Z
    (fun _ ↦ memLp_crossoverCompactWickScore _ _ _) (fun _ _ ↦ memLp_crossoverCompactWickScore _ _ _)
    v (18*(M₀*D^3)^2).toNNReal
    (fun m ↦ by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono (hv m)) hCLT hMoment e he hApprox
  exact ⟨σ,hσ,hSecond⟩

theorem exists_tendstoInDistribution_crossoverCompactWickScore [Nonempty I] (H : I→M)
    {δ q₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (h₀ : 0≤q₀) (h₀' : q₀≤1-δ)
    (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    ∃ σ : ℝ≥0, TendstoInDistribution
      (fun n ↦ crossoverCompactWickScore H (crossoverScalarARWeight (q n) (L n)) (L n))
      atTop (id : ℝ→ℝ) (fun n ↦ μ[L n]) (gaussianReal 0 σ) := by
  obtain ⟨σ,hσ,_⟩ := exists_gaussianLimit_and_secondMoment_crossoverCompactWickScore H hδ hδ'
    h₀ h₀' q hq hBulk L hL
  exact ⟨σ,hσ⟩

end NHBandPoisson
