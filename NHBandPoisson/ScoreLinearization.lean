module

public import NHBandPoisson.FlatScoreLinear
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Module.Convex

/-! The uniform quadratic error in the flat approximation to a local score. -/

@[expose] public section

open scoped BigOperators ContDiff

namespace NHBandPoisson

private theorem hasDerivAt_bondResponseAlong_zero (q a b : ℝ) :
    HasDerivAt (fun t ↦ bondResponse q (Real.exp (t * a)) (Real.exp (t * b)))
      (((2 - q) * a + (2 * q - 1) * b) / 9) 0 := by
  let E (t : ℝ) := Real.exp (t * a)
  let F (t : ℝ) := Real.exp (t * b)
  let D (t : ℝ) := 1 + E t + F t
  have hE : HasDerivAt E a 0 := by
    have h := (Real.hasDerivAt_exp (0 * a)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const a)
    simpa only [E, Function.comp_def, id_eq, zero_mul, Real.exp_zero, one_mul] using h
  have hF : HasDerivAt F b 0 := by
    have h := (Real.hasDerivAt_exp (0 * b)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const b)
    simpa only [F, Function.comp_def, id_eq, zero_mul, Real.exp_zero, one_mul] using h
  have hD : HasDerivAt D (a + b) 0 := (hE.const_add 1).add hF
  have h0 : D 0 ≠ 0 := by norm_num [D, E, F]
  have hfirst := hE.div hD h0
  have hsecond := ((hasDerivAt_const (0 : ℝ) 1).sub
    ((hasDerivAt_const (0 : ℝ) (3 * q)).div hD h0))
  convert hfirst.mul hsecond using 1
  · funext t
    rfl
  · dsimp only [D, E, F]
    norm_num
    ring

/-- The derivative of a local score along a line through flat masses. -/
theorem hasDerivAt_localScoreAlong_zero (q u v w : ℝ) :
    HasDerivAt (fun t ↦ localScore q (t * u) (t * v) (t * w))
      (2 * (1 - q) / 3 * v + (2 * q - 1) / 9 * ((v - u) + (v - w))) 0 := by
  convert (hasDerivAt_bondResponseAlong_zero q v (-u)).sub
    (hasDerivAt_bondResponseAlong_zero q (-v) w) using 1
  · funext t
    simp only [localScore, Pi.sub_apply, mul_neg]
  · ring

private abbrev ScoreArgs := ℝ × ℝ × ℝ × ℝ

private noncomputable def scoreEval (p : ScoreArgs) : ℝ :=
  localScore p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem contDiff_scoreEval : ContDiff ℝ 2 scoreEval := by
  have hbr (f g : ScoreArgs → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
      ContDiff ℝ 2 (fun p ↦ bondResponse p.1 (Real.exp (f p)) (Real.exp (g p))) := by
    let E (p : ScoreArgs) := Real.exp (f p)
    let G (p : ScoreArgs) := Real.exp (g p)
    let D (p : ScoreArgs) := 1 + E p + G p
    have hE : ContDiff ℝ 2 E := Real.contDiff_exp.comp hf
    have hG : ContDiff ℝ 2 G := Real.contDiff_exp.comp hg
    have hD : ContDiff ℝ 2 D := (contDiff_const.add hE).add hG
    have hD₀ (p : ScoreArgs) : D p ≠ 0 := by dsimp [D, E, G]; positivity
    have hq : ContDiff ℝ 2 (fun p : ScoreArgs ↦ (3 : ℝ) * p.1) :=
      contDiff_const.mul contDiff_fst
    exact (hE.div hD hD₀).mul (contDiff_const.sub (hq.div hD hD₀))
  have hu : ContDiff ℝ 2 (fun p : ScoreArgs ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 2 (fun p : ScoreArgs ↦ p.2.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hw : ContDiff ℝ 2 (fun p : ScoreArgs ↦ p.2.2.2) := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (hbr _ _ hv hu.neg).sub (hbr _ _ hv.neg hw)

noncomputable def localScoreRemainder (q : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  localScore q p.1 p.2.1 p.2.2 -
    (2 * (1 - q) / 3 * p.2.1 +
      (2 * q - 1) / 9 * ((p.2.1 - p.1) + (p.2.1 - p.2.2)))

private theorem localScoreRemainder_eq_fderiv (q : ℝ) (p : ℝ × ℝ × ℝ) :
    localScoreRemainder q p = scoreEval (q, p) - fderiv ℝ scoreEval (q, 0) (0, p) := by
  let a : ScoreArgs := (q, 0)
  let d : ScoreArgs := (0, p)
  let line (t : ℝ) := a + t • d
  have hLine : HasDerivAt line d 0 := by
    simpa only [line, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add a
  have h := ((contDiff_scoreEval.differentiable (by norm_num) (line 0)).hasFDerivAt.comp_hasDerivAt 0 hLine)
  have hLine₀ : line 0 = a := by simp [line]
  rw [hLine₀] at h
  have hEval : scoreEval ∘ line = fun t ↦ localScore q (t * p.1) (t * p.2.1) (t * p.2.2) := by
    funext t
    simp [scoreEval, line, a, d, smul_eq_mul]
  rw [hEval] at h
  unfold localScoreRemainder a d scoreEval at *
  rw [h.unique (hasDerivAt_localScoreAlong_zero q p.1 p.2.1 p.2.2)]

/-- The local score remainder is Lipschitz on radius-`r` cubes with
a constant of order `r`, uniformly in the energy. -/
theorem exists_localScoreRemainder_lipschitz :
    ∃ C > (0 : ℝ), ∀ {q r : ℝ}, 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      ∀ {p p' : ℝ × ℝ × ℝ}, ‖p‖ ≤ r → ‖p'‖ ≤ r →
        |localScoreRemainder q p - localScoreRemainder q p'| ≤ C * r * ‖p - p'‖ := by
  let K : Set ScoreArgs :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hcK : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  have hD : ContDiff ℝ 1 (fderiv ℝ scoreEval) := contDiff_scoreEval.fderiv_right (by norm_num)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hD.continuous_fderiv one_ne_zero).continuousOn
  let C := max B 0 + 1
  have hC : 0 < C := by unfold C; linarith only [le_max_right B 0]
  have hCB : B ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro q r hq hq' hr hr' p p' hp hp'
  let x : ScoreArgs := (q, 0)
  let S := K ∩ Metric.closedBall x r
  have hxK : x ∈ K := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
    exact ⟨⟨hq, hq'⟩, h0, h0, h0⟩
  have hBound (z : ScoreArgs) (hz : z ∈ S) : ‖fderiv ℝ scoreEval z - fderiv ℝ scoreEval x‖ ≤ C * r := by
    have hz' := Metric.mem_closedBall.mp hz.2
    rw [dist_eq_norm] at hz'
    exact (hcK.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hD.differentiable one_ne_zero z)
      (fun z hz ↦ (hB z hz).trans hCB) hxK hz.1).trans (mul_le_mul_of_nonneg_left hz' hC.le)
  have hpS (u : ℝ × ℝ × ℝ) (hu : ‖u‖ ≤ r) : (q, u) ∈ S := by
    have hu' : |u.1| ≤ r ∧ |u.2.1| ≤ r ∧ |u.2.2| ≤ r := by
      simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hu
    refine ⟨⟨⟨hq, hq'⟩, abs_le.mp (hu'.1.trans hr'), abs_le.mp (hu'.2.1.trans hr'), abs_le.mp (hu'.2.2.trans hr')⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ((q, u) : ScoreArgs) - x = (0, u) := by ext <;> simp [x]
    rw [hsub, Prod.norm_def, norm_zero]
    exact max_le hr hu
  have h := (hcK.inter (convex_closedBall x r)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ contDiff_scoreEval.differentiable (by norm_num) z) hBound (hpS p' hp') (hpS p hp)
  have hSub : ((q, p) : ScoreArgs) - (q, p') = (0, p) - (0, p') := by ext <;> simp
  have hNorm : ‖((q, p) : ScoreArgs) - (q, p')‖ = ‖p - p'‖ := by
    change ‖((q - q, p - p') : ScoreArgs)‖ = _
    rw [sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hNorm, hSub, map_sub, Real.norm_eq_abs] at h
  rw [localScoreRemainder_eq_fderiv, localScoreRemainder_eq_fderiv]
  convert h using 2
  ring

/-- Uniform quadratic remainder for the linearization of a ring score. The
constant stays independent of the bulk parameter and of the ring length. -/
theorem exists_localScore_quadratic_error :
    ∃ C > (0 : ℝ), ∀ (q u v w r : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      |u| ≤ r → |v| ≤ r → |w| ≤ r →
      |localScore q u v w -
        (2 * (1 - q) / 3 * v + (2 * q - 1) / 9 * ((v - u) + (v - w)))| ≤ C * r ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_localScoreRemainder_lipschitz
  refine ⟨C, hC, ?_⟩
  intro q u v w r hq hq' hr hr' hu hv hw
  let p : ℝ × ℝ × ℝ := (u, v, w)
  have hp : ‖p‖ ≤ r := by simpa only [p, Prod.norm_def, Real.norm_eq_abs, max_le_iff] using ⟨hu, hv, hw⟩
  have h' := h hq hq' hr hr' hp (show ‖(0 : ℝ × ℝ × ℝ)‖ ≤ r by simpa only [norm_zero])
  have hZero : localScoreRemainder q 0 = 0 := by simp [localScoreRemainder, localScore]
  rw [hZero, sub_zero, sub_zero] at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring))

theorem exists_periodicScore_quadratic_error :
    ∃ C > (0 : ℝ), ∀ (q r : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ r → r ≤ 1 →
      ∀ {ℓ : ℕ} (y : Fin ℓ → ℝ), (∀ j, |y j| ≤ r) →
        ∀ i, |periodicScore q y i - flatScoreLinear q ℓ y i| ≤ C * r ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_localScore_quadratic_error
  refine ⟨C, hC, fun q r hq₀ hq₁ hr₀ hr₁ ℓ y hy i ↦ ?_⟩
  rw [periodicScore, flatScoreLinear_apply]
  exact h q _ _ _ r hq₀ hq₁ hr₀ hr₁ (hy _) (hy _) (hy _)

end NHBandPoisson
