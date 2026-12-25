module

public import NHBandPoisson.PhysicalBlockProfileCoupling
public import NHBandPoisson.BlockProfileObservation

/-! Bijections in spectral windows give vague convergence of
the entire eigenline profile observations. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped CompactlySupported Topology

namespace NHBandPoisson

open LocallyFiniteBorelObservation

theorem abs_testIntegral_profile_sub_le_of_matching {W L : ℕ} {r η : ℝ} {k : ℕ} (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) (x : MarkedPoissonSample.State) (f : C_c(BlockProfilePoint, ℝ))
    (hSupport : ∀ b w ν, (k : ℝ) ≤ ‖w‖ → f (b, (w, ν)) = 0)
    (hNear : ∀ (b : Bool) (p q : ℂ × BlockProfileMark),
      p.1 ∈ ball (0 : ℂ) k → q.1 ∈ ball (0 : ℂ) k → dist p q ≤ r →
        |f (b, p) - f (b, q)| ≤ η)
    (h : BlockProfileWindowMatchesWithin r k (ball (0 : ℂ) k) s z A x) :
    |testIntegral f (periodicBlockProfileObservation s z A) -
      testIntegral f (MarkedPoissonSample.profileConfiguration x)| ≤
        2 * (Fintype.card (SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x)
          (ball (0 : ℂ) k)) : ℝ) * η := by
  let B := ball (0 : ℂ) k
  let J := SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B
  obtain ⟨e, g, hg⟩ := h
  let p (b : Bool) (j : J) : ℂ × BlockProfileMark :=
    ((spectralWindowPoint (g b (e.symm j))).1, periodicProfileMark b A (g b (e.symm j)).val)
  let q (j : J) : ℂ × BlockProfileMark :=
    ((spectralWindowPoint j).1, blockDiracMark (spectralWindowPoint j).2)
  have hP (b : Bool) (j : J) : dist (p b j) (q j) ≤ r := by
    have h₁ := (hg (e.symm j) b).2.1
    have h₂ := (hg (e.symm j) b).2.2
    rw [Equiv.apply_symm_apply] at h₁ h₂
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨h₁, (dist_periodicProfileMark_dirac _ _ _ _).trans_le h₂⟩
  have hRelabel (b : Bool) :
      (∑ i : SpectralWindowLabels (periodicLocationPoints false b s z A) B,
        f (b, (spectralWindowPoint i).1, periodicProfileMark b A i.val)) =
          ∑ j : J, f (b, p b j) :=
    ((e.symm.trans (g b)).sum_comp (fun i ↦
      f (b, (spectralWindowPoint i).1, periodicProfileMark b A i.val))).symm
  rw [testIntegral_periodicBlockProfileObservation s z A (B := B) f (fun b w ν hw ↦
    hSupport b w ν (le_of_not_gt (by simpa only [B, mem_ball, dist_zero_right] using hw))),
    MarkedPoissonSample.testIntegral_profileConfiguration_eq_window x f hSupport]
  simp_rw [hRelabel]
  change |(∑ b, ∑ j : J, f (b, p b j)) - (∑ b, ∑ j : J, f (b, q j))| ≤ 2 * (Fintype.card J : ℝ) * η
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : Bool, |∑ j : J, (f (b, p b j) - f (b, q j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Bool, ∑ j : J, |f (b, p b j) - f (b, q j)| :=
      Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Bool, ∑ _j : J, η := Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun j _ ↦
      hNear b (p b j) (q j) (g b (e.symm j)).property j.property (hP b j)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem tendsto_periodicBlockProfileObservation_of_matching {I : Type*} {l : Filter I} {W L : I → ℕ}
    (A : (n : I) → BandMatrix (W n) (L n)) (s : I → ℝ) (z : I → ℂ) (x : MarkedPoissonSample.State)
    (h : ∀ (k : ℕ) (r : ℝ), 0 < r → ∀ᶠ n in l,
      BlockProfileWindowMatchesWithin r k (ball (0 : ℂ) k) (s n) (z n) (A n) x) :
    Tendsto (fun n ↦ periodicBlockProfileObservation (s n) (z n) (A n)) l
      (𝓝 (MarkedPoissonSample.profileConfiguration x)) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  obtain ⟨k, hk⟩ := exists_nat_spectral_bound_on_profileTest f
  let J := SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) (ball (0 : ℂ) k)
  let C : ℝ := 2 * (Fintype.card J : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (C + 1)
  have hDen : 0 < C + 1 := by linarith only [hC]
  have hη : 0 < η := div_pos hε hDen
  let S := closedBall (0 : ℂ) k ×ˢ (univ : Set BlockProfileMark)
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_univ
  have hU (b : Bool) : UniformContinuousOn (fun p : ℂ × BlockProfileMark ↦ f (b, p)) S :=
    hS.uniformContinuousOn_of_continuous ((f.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  choose d hd hMod using fun b ↦ Metric.uniformContinuousOn_iff.mp (hU b) η hη
  let r := min (d false) (d true) / 2
  have hr : 0 < r := half_pos (lt_min (hd false) (hd true))
  have hlt (b : Bool) : r < d b := by
    cases b
    · have hle := min_le_left (d false) (d true)
      have hPos := hd false
      change min (d false) (d true) / 2 < d false
      linarith only [hle, hPos]
    · have hle := min_le_right (d false) (d true)
      have hPos := hd true
      change min (d false) (d true) / 2 < d true
      linarith only [hle, hPos]
  have hNear (b : Bool) (p q : ℂ × BlockProfileMark)
      (hp : p.1 ∈ ball (0 : ℂ) k) (hq : q.1 ∈ ball (0 : ℂ) k) (hpq : dist p q ≤ r) :
      |f (b, p) - f (b, q)| ≤ η := by
    have hh := hMod b p ⟨ball_subset_closedBall hp, mem_univ _⟩ q
      ⟨ball_subset_closedBall hq, mem_univ _⟩ (hpq.trans_lt (hlt b))
    simpa only [Real.dist_eq] using hh.le
  filter_upwards [h k r hr] with n hn
  rw [Real.dist_eq]
  apply (abs_testIntegral_profile_sub_le_of_matching (s n) (z n) (A n) x f hk hNear hn).trans_lt
  change C * η < ε
  have he : η * (C + 1) = ε := div_mul_cancel₀ _ hDen.ne'
  nlinarith only [he, hη]

end NHBandPoisson
