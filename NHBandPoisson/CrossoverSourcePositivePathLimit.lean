module

public import NHBandPoisson.CrossoverMeshIntegral
public import NHBandPoisson.GinibreSimplexSchurIntegral
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! The microscopic positive source of the actual Schur-mass integral
converges on the regular frame tube to the continuous frame cost. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Elementwise Topology Uniformity

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem norm_frameMassThreePointAverage_sub_le_of_neighbor {L : ℕ}
    (e : Equiv.Perm (Fin L)) (F : Fin L → M) {η : ℝ}
    (hDiff : ∀ i, ‖F (e i) - F i‖ ≤ η) (i : Fin L) :
    ‖frameMassThreePointAverage e F i - F i‖ ≤ (2 / 3 : ℝ) * η := by
  have hPrev : ‖F (e.symm i) - F i‖ ≤ η := by
    rw [← norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hDiff (e.symm i)
  have hEq : frameMassThreePointAverage e F i - F i =
      (1 / 3 : ℂ) • ((F (e.symm i) - F i) + (F (e i) - F i)) := by
    unfold frameMassThreePointAverage
    module
  rw [hEq, norm_smul]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hPrev (hDiff i)))
    (by positivity)).trans_eq (by ring)

theorem ginibreSchurMassCost_real_smul_source {l : ℕ}
    (F : Fin (l + 1) → M) (A : M) (a : ℝ) :
    ginibreSchurMassCost F ((a : ℂ) • A) = a^2 * ginibreSchurMassCost F A := by
  unfold ginibreSchurMassCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]

private theorem continuousAt_crossoverSourcePositiveCost (A : M) (x : M × M)
    (hInv : IsUnit x.2.det) :
    ContinuousAt (fun v : M × M ↦ (Aᴴ * v.1 * A * v.2⁻¹).trace.re) x := by
  have h : ContinuousAt (fun B : M ↦ B⁻¹) x.2 := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hInv.ne_zero
  have hF : Continuous (fun v : M × M ↦ Aᴴ * v.1 * A) :=
    (continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const
  have hProd : ContinuousAt (fun v : M × M ↦ Aᴴ * v.1 * A * v.2⁻¹) x :=
    hF.continuousAt.mul (h.comp continuous_snd.continuousAt)
  exact (Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.comp hProd

set_option maxHeartbeats 1050000 in
theorem tendsto_crossoverRingSchurSourceCost
    {l W : ℕ → ℕ} (A : M) (F : ∀ j, Fin (l j + 1) → M) (f : C(unitInterval, M))
    (hL : Tendsto l atTop atTop) (hW : ∀ᶠ j in atTop, 0 < W j)
    (hDet : ∀ s, IsUnit (f s).det)
    (hStep : ∀ η > 0, ∀ᶠ j in atTop, ∀ i, ‖F j (finRotate (l j + 1) i) - F j i‖ ≤ η)
    (hGrid : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ‖F j i - f (crossoverGridEndpoint (l j) i.castSucc)‖ ≤ η) :
    Tendsto (fun j ↦ (W j : ℝ) * ginibreSchurMassCost (F j)
      (((Real.sqrt ((W j : ℝ) * ((l j + 1 : ℕ) : ℝ)))⁻¹ : ℝ) • A))
      atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, (Aᴴ * f (projIcc 0 1 zero_le_one s) *
        A * (f (projIcc 0 1 zero_le_one s))⁻¹).trace.re)) := by
  let T (x : M × M) := (Aᴴ * x.1 * A * x.2⁻¹).trace.re
  let diag (s : unitInterval) := (f s, f s)
  have hDiag : Continuous diag := f.continuous.prodMk f.continuous
  have hK : IsCompact (range diag) := isCompact_range hDiag
  have hAt (x : M × M) (hx : x ∈ range diag) : ContinuousAt T x := by
    obtain ⟨s, rfl⟩ := hx
    exact continuousAt_crossoverSourcePositiveCost A (diag s) (hDet s)
  let S (j : ℕ) := frameMassThreePointAverage (finRotate (l j + 1)) (F j)
  let g : C(unitInterval, ℝ) := ⟨T ∘ diag,
    continuous_iff_continuousAt.mpr fun s ↦ (hAt (diag s) (mem_range_self s)).comp hDiag.continuousAt⟩
  have hRiemann := (tendsto_crossoverGrid_leftAverage_integral g).comp hL
  have hSite (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ i : Fin (l j + 1),
      |T (F j i, S j i) - g (crossoverGridEndpoint (l j) i.castSucc)| ≤ ε := by
    have hU := hK.uniformContinuousAt_of_continuousAt T hAt
      (Metric.dist_mem_uniformity hε)
    obtain ⟨δ, hδ, hU'⟩ := Metric.mem_uniformity_dist.mp hU
    have hδ' : 0 < δ / 3 := by positivity
    filter_upwards [hStep (δ / 3) hδ', hGrid (δ / 3) hδ'] with j hj hF
    intro i
    let s := crossoverGridEndpoint (l j) i.castSucc
    have hB : ‖F j i - f s‖ ≤ δ / 3 := hF i
    have hS : ‖S j i - f s‖ ≤ (2 / 3 : ℝ) * (δ / 3) + δ / 3 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (F j i) _).trans
        (add_le_add (norm_frameMassThreePointAverage_sub_le_of_neighbor _ _ hj i) hB)
    have hDist : dist (diag s) (F j i, S j i) < δ := by
      change max (dist (f s) (F j i)) (dist (f s) (S j i)) < δ
      rw [max_lt_iff, dist_comm (f s) (F j i), dist_comm (f s) (S j i), dist_eq_norm, dist_eq_norm]
      exact ⟨hB.trans_lt (by linarith), hS.trans_lt (by linarith)⟩
    have h := (hU' hDist) (mem_range_self s)
    change dist (g s) (T (F j i, S j i)) < ε at h
    rw [dist_comm, Real.dist_eq] at h
    exact h.le
  have hErr : Tendsto (fun j ↦ |(∑ i : Fin (l j + 1),
      (T (F j i, S j i) - g (crossoverGridEndpoint (l j) i.castSucc))) /
        ((l j + 1 : ℕ) : ℝ)|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hSite (ε / 2) (by positivity)] with j hj
    rw [Real.dist_eq, sub_zero, abs_abs, abs_div,
      abs_of_nonneg (show 0 ≤ ((l j + 1 : ℕ) : ℝ) by positivity)]
    refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hj i)) (Nat.cast_nonneg _)).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
    · linarith
    · positivity
  have hMean : Tendsto (fun j ↦ (∑ i : Fin (l j + 1), T (F j i, S j i)) /
      ((l j + 1 : ℕ) : ℝ)) atTop (𝓝 (∫ s : ℝ in (0 : ℝ)..1, g (projIcc 0 1 zero_le_one s))) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using hErr)).add hRiemann
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards with j
    simp only [Function.comp_apply, ← Nat.cast_succ, Finset.sum_sub_distrib, sub_div, sub_add_cancel]
  apply hMean.congr'
  filter_upwards [hW] with j hj
  let w := (W j : ℝ)
  let L := ((l j + 1 : ℕ) : ℝ)
  change ginibreSchurMassCost (F j) A / L =
    w * ginibreSchurMassCost (F j) ((↑((Real.sqrt (w * L))⁻¹) : ℂ) • A)
  rw [ginibreSchurMassCost_real_smul_source, inv_pow, Real.sq_sqrt (by positivity)]
  have hw : 0 < w := by unfold w; exact_mod_cast hj
  have hLpos : 0 < L := by unfold L; positivity
  field_simp

end NHBandPoisson
