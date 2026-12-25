module

public import NHBandPoisson.CrossoverPositiveDefectSiteCost
public import NHBandPoisson.GinibreFrameClippingGramChart
public import NHBandPoisson.GinibreBandedInverse

/-! The one-site beta action is quadratic near the identity and
bounded away from zero outside each fixed chart. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin (k+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)

theorem norm_posDef_sub_one_le_two_sqrt_spectralCost {A : M} (hA : A.PosDef)
    (hSmall : frameMassLogSpectralCost A hA ≤ 1) :
    ‖A-1‖ ≤ 2*Real.sqrt (frameMassLogSpectralCost A hA) := by
  let s (i : I) := Real.log (hA.isHermitian.eigenvalues i)
  let t := frameMassLogSpectralCost A hA
  let r := Real.sqrt t
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ le_min (sq_nonneg (s i)) (abs_nonneg _)
  have hr := Real.sqrt_nonneg t
  have hr₁ : r ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hSmall
  have h (i : I) : |s i| ≤ r := by
    have hTerm : min ((s i)^2) |s i| ≤ t :=
      Finset.single_le_sum (f := fun j ↦ min ((s j)^2) |s j|)
        (fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    have hSmall' : |s i| ≤ 1 := by
      by_contra! hh
      have hSq : 1 < (s i)^2 := by
        rw [← sq_abs]
        nlinarith only [hh,abs_nonneg (s i)]
      exact (not_lt_of_ge (hTerm.trans hSmall)) (lt_min hSq hh)
    have hSq : (s i)^2 ≤ |s i| := by
      rw [← sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg (s i)) (sub_nonneg.mpr hSmall')]
    rw [min_eq_left hSq,← sq_abs] at hTerm
    exact (Real.le_sqrt (abs_nonneg _) ht).2 hTerm
  have hN := norm_posDef_sub_one_le_of_log_eigenvalues A hA hr h
  have hE := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hr] : |r| ≤ 1)
  rw [abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr))] at hE
  exact hN.trans hE

private theorem norm_frameCoordinates_le_norm_hermitian (x : X) :
    ‖x‖ ≤ ‖hermitianMatrixOfCoordinates x‖ := by
  let Y := hermitianMatrixOfCoordinates x
  rw [Prod.norm_def,max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg Y)).2 ?_⟩
  · intro i
    simpa only [Y,hermitianMatrixOfCoordinates_diag,Complex.norm_real] using
      norm_entry_le_ginibreL2OperatorNorm Y i i
  · rintro ⟨i,j,hj⟩
    simpa only [Y,hermitianMatrixOfCoordinates_above x hj] using
      norm_entry_le_ginibreL2OperatorNorm Y i j

theorem exists_crossoverPositiveDefectSiteCost_quadratic_lower (k : ℕ) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        c*‖x‖^2 ≤ crossoverPositiveDefectSiteCost x := by
  obtain ⟨r,C,hr,hC,hB⟩ := exists_norm_ginibreFramePairLeftDeviation_sub_le_quadratic (k := k)
  let ε := min r (min 1 ((2*C)⁻¹))
  let c := schurScalarCoercivityConstant/16
  have hε : 0 < ε := lt_min hr (lt_min zero_lt_one (inv_pos.mpr (by positivity)))
  refine ⟨ε,c,hε,by unfold c; exact div_pos schurScalarCoercivityConstant_pos (by norm_num),?_⟩
  intro x hx
  let A := crossoverFrameLeftGram x
  let T := frameMassLogSpectralCost A (posDef_crossoverFrameLeftGram x)
  let Y := hermitianMatrixOfCoordinates x
  have hxC : C*‖x‖ ≤ 1/2 := by
    have he : ‖x‖≤(2*C)⁻¹ := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h := mul_le_mul_of_nonneg_left he hC.le
    refine h.trans_eq ?_
    field_simp
  have hd : ‖A-1-Y‖ ≤ (1/2)*‖x‖ := by
    change ‖ginibreFramePairLeftDeviation x - hermitianMatrixOfCoordinates x‖ ≤ _
    refine (hB x (hx.trans (min_le_left _ _))).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hxC (norm_nonneg x)]
  have hY : ‖x‖ ≤ ‖A-1‖ + ‖A-1-Y‖ := calc
    ‖x‖ ≤ ‖Y‖ := norm_frameCoordinates_le_norm_hermitian x
    _ = ‖(A-1)-(A-1-Y)‖ := congrArg norm (by abel)
    _ ≤ _ := norm_sub_le (A-1) (A-1-Y)
  have hxA : ‖x‖ ≤ 2*‖A-1‖ := by linarith only [hY,hd]
  have hSq : ‖x‖^2 ≤ 16*T := by
    by_cases hT : T ≤ 1
    · have hi := norm_posDef_sub_one_le_two_sqrt_spectralCost (posDef_crossoverFrameLeftGram x) hT
      have hlt : ‖x‖ ≤ 4*Real.sqrt T := by linarith only [hxA,hi]
      have hPow := pow_le_pow_left₀ (norm_nonneg x) hlt 2
      have h₀ : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ le_min (sq_nonneg _) (abs_nonneg _)
      rwa [mul_pow,Real.sq_sqrt h₀,show (4:ℝ)^2=16 by norm_num] at hPow
    · have hx₁ : ‖x‖ ≤ 1 := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith only [pow_le_pow_left₀ (norm_nonneg x) hx₁ 2,lt_of_not_ge hT]
  have hJ := frameMassPairJensenGap_lower A (posDef_crossoverFrameLeftGram x)
  exact ((mul_le_mul_of_nonneg_left hSq
    (div_nonneg schurScalarCoercivityConstant_pos.le (by norm_num : (0:ℝ) ≤ 16))).trans_eq
    (by ring)).trans hJ

theorem exists_crossoverPositiveDefectSiteCost_gap (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ x : HermitianMatrixCoordinates (k+1), ε < ‖x‖ →
      a ≤ crossoverPositiveDefectSiteCost x := by
  let AType := Matrix (Fin (k+1)) (Fin (k+1)) ℂ
  let G := ginibreFrameCoordinatesOfGram (k+1) ∘ hermitianMatrixReadout (n := k+1)
  have hG : ContinuousAt G (1:AType) :=
    (continuousAt_ginibreFrameCoordinatesOfGram_readout_one (k+1)).comp
      (continuous_hermitianMatrixReadout (k+1)).continuousAt
  have hG₁ : G 1 = 0 := ginibreFrameCoordinatesOfGram_readout_one (k+1)
  obtain ⟨b,hb,hNear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hG.eventually (Metric.ball_mem_nhds (G 1) hε))
  let u := min 1 (b/4)
  let t := u^2
  have hu : 0 < u := lt_min zero_lt_one (by positivity)
  have ht : 0 < t := sq_pos_of_pos hu
  refine ⟨schurScalarCoercivityConstant*t,mul_pos schurScalarCoercivityConstant_pos ht,?_⟩
  intro x hx
  by_contra! hn
  let A := crossoverFrameLeftGram x
  let T := frameMassLogSpectralCost A (posDef_crossoverFrameLeftGram x)
  have hT : T < t := lt_of_mul_lt_mul_left
    ((frameMassPairJensenGap_lower A (posDef_crossoverFrameLeftGram x)).trans_lt hn)
    schurScalarCoercivityConstant_pos.le
  have ht₁ : t ≤ 1 := by
    unfold t
    simpa only [one_pow] using pow_le_pow_left₀ hu.le (min_le_left 1 (b/4)) 2
  have hU : Real.sqrt T ≤ u :=
    (Real.sqrt_le_sqrt hT.le).trans_eq (Real.sqrt_sq hu.le)
  have hN := norm_posDef_sub_one_le_two_sqrt_spectralCost
    (posDef_crossoverFrameLeftGram x) (hT.le.trans ht₁)
  have hbA : A ∈ Metric.ball (1:AType) b := by
    rw [Metric.mem_ball,dist_eq_norm]
    have hu' := min_le_right (1:ℝ) (b/4)
    change u ≤ b/4 at hu'
    linarith only [hN,hU,hu',hb]
  have hX : G A = x := ginibreFrameCoordinatesOfGram_leftInverse (k+1) x
  have h := hNear A hbA
  rw [hG₁,hX,dist_zero_right] at h
  exact (not_lt_of_ge h.le) hx

theorem abs_ginibreHermitianTangentComponent_le_two_norm (x : X)
    (p : GinibreHermitianComponent (k+1)) :
    |ginibreHermitianTangentComponent x p| ≤ 2*‖x‖ := by
  have hs : Real.sqrt 2 ≤ 2 := by
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] using
      Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2^2)
  rcases p with i | p
  · change |x.1 i| ≤ _
    have hi : |x.1 i| ≤ ‖x.1‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x.1 i
    exact hi.trans ((norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
  · have hp (p : FlagLowerEntry (k+1)) : ‖x.2 p‖ ≤ ‖x‖ :=
      (norm_le_pi_norm x.2 p).trans (norm_snd_le x)
    rcases p with p | p
    · change |Real.sqrt 2*(x.2 p).re| ≤ _
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hs ((Complex.abs_re_le_norm _).trans (hp p))
        (abs_nonneg _) (by norm_num)
    · change |Real.sqrt 2*(x.2 p).im| ≤ _
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hs ((Complex.abs_im_le_norm _).trans (hp p))
        (abs_nonneg _) (by norm_num)

theorem exists_crossoverPositiveDefectChart_bounds (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {ε : ℝ}, 0 < ε → ∃ r a : ℝ, 0 < r ∧ 0 < a ∧
      (∀ x : HermitianMatrixCoordinates (k+1), ‖x‖ ≤ r →
        (∀ p : GinibreHermitianComponent (k+1), |ginibreHermitianTangentComponent x p| ≤ ε) ∧
        (c/2)*(∑ p : GinibreHermitianComponent (k+1), (ginibreHermitianTangentComponent x p)^2) ≤
          (δ/4)*crossoverPositiveDefectSiteCost x) ∧
      (∀ x : HermitianMatrixCoordinates (k+1), r < ‖x‖ → a ≤ crossoverPositiveDefectSiteCost x) := by
  let K := GinibreHermitianComponent (k+1)
  obtain ⟨r₀,c₀,hr₀,hc₀,hBound⟩ := exists_crossoverPositiveDefectSiteCost_quadratic_lower k
  let B := 1 + 4*(Fintype.card K:ℝ)
  let c := min 1 (δ*c₀/(2*B))
  have hB : 0 < B := by unfold B; positivity
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c,hc,min_le_left _ _,?_⟩
  intro ε hε
  let r := min r₀ (ε/2)
  have hr : 0 < r := lt_min hr₀ (half_pos hε)
  obtain ⟨a,ha,hGap⟩ := exists_crossoverPositiveDefectSiteCost_gap k hr
  refine ⟨r,a,hr,ha,?_,hGap⟩
  intro x hx
  have hq := hBound x (hx.trans (min_le_left _ _))
  refine ⟨fun p ↦ (abs_ginibreHermitianTangentComponent_le_two_norm x p).trans ?_,?_⟩
  · linarith only [hx.trans (min_le_right r₀ (ε/2))]
  have hS : (∑ p : K, (ginibreHermitianTangentComponent x p)^2) ≤ B*‖x‖^2 := by
    calc
      _ ≤ ∑ _ : K, (2*‖x‖)^2 := Finset.sum_le_sum fun p _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_ginibreHermitianTangentComponent_le_two_norm x p) 2
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,B]
        nlinarith only [sq_nonneg ‖x‖]
  have hC : (c/2)*B ≤ (δ/4)*c₀ := by
    have h := mul_le_mul_of_nonneg_right (min_le_right 1 (δ*c₀/(2*B))) hB.le
    have he : δ*c₀/(2*B)*B = δ*c₀/2 := by field_simp
    rw [he] at h
    nlinarith only [h]
  exact (mul_le_mul_of_nonneg_left hS (half_pos hc).le).trans
    ((by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC (sq_nonneg ‖x‖) :
      (c/2)*(B*‖x‖^2) ≤ (δ/4)*(c₀*‖x‖^2)).trans
        (mul_le_mul_of_nonneg_left hq (by positivity)))

end NHBandPoisson
