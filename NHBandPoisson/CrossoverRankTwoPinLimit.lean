module

public import NHBandPoisson.CrossoverRankTwoFiniteSchurSource

/-! Integrating the upper Schur pin commutes with the regular rank-two
frame limit, including bounded pin-dependent tests by L¹ convergence. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem integral_exp_neg_schurPin_of_square {A : ℝ} (hA : 0 < A) (c : ℝ) (d : ℂ) (E : ℂ → ℝ)
    (h : ∀ u, E u = c+A*Complex.normSq (u+d)) :
    (∫ u, Real.exp (-E u)) = Real.exp (-c)*(Real.pi/A) := by
  let f (u : ℂ) := Real.exp (-(A*‖u‖^2))
  have e (u : ℂ) : Real.exp (-E u) = Real.exp (-c)*f (u+d) := by
    rw [h,neg_add,Real.exp_add,Complex.normSq_eq_norm_sq]
  simp_rw [e,integral_const_mul,integral_add_right_eq_self (f := f)]
  rw [show (∫ u, f u) = Real.pi/A from integral_complex_exp_neg_mul_norm_sq hA]

private def schurPinPrecision (E : ℂ → ℝ) := (E 1 + E (-1))/2 - E 0
private def schurPinMinimum (E : ℂ → ℝ) :=
  let A := schurPinPrecision E
  E 0 - (((E 1 - E (-1))/4)^2 + ((E Complex.I - E 0 - A)/2)^2)/A

private theorem schurPin_recover {A : ℝ} (_hA : 0 < A) (c : ℝ) (d : ℂ) (E : ℂ → ℝ)
    (h : ∀ u, E u = c+A*Complex.normSq (u+d)) :
    schurPinPrecision E = A ∧ schurPinMinimum E = c := by
  have hP : schurPinPrecision E = A := by
    simp [schurPinPrecision, h, Complex.normSq_apply]
    ring
  refine ⟨hP,?_⟩
  simp [schurPinMinimum, hP, h, Complex.normSq_apply]
  field_simp [_hA.ne']
  ring

theorem tendsto_integral_abs_schurPin_sub_of_cost
    (E : ℕ → ℂ → ℝ) (G : ℂ → ℝ)
    (hE : ∀ n, ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, E n u = c+A*Complex.normSq (u+d))
    (hG : ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, G u = c+A*Complex.normSq (u+d))
    (h : ∀ u, Tendsto (fun n ↦ E n u) atTop (𝓝 (G u))) :
    Tendsto (fun n ↦ ∫ u : ℂ, |Real.exp (-E n u) - Real.exp (-G u)|) atTop (𝓝 0) := by
  let p n u := Real.exp (-E n u)
  let q u := Real.exp (-G u)
  have hMass (H : ℂ → ℝ) (hH : ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, H u = c+A*Complex.normSq (u+d)) :
      (∫ u, Real.exp (-H u)) = Real.exp (-schurPinMinimum H) * (Real.pi/schurPinPrecision H) ∧
        0 < schurPinPrecision H ∧ Integrable (fun u ↦ Real.exp (-H u)) := by
    obtain ⟨A,hA,c,d,he⟩ := hH
    obtain ⟨hP,hC⟩ := schurPin_recover hA c d H he
    rw [hP,hC,integral_exp_neg_schurPin_of_square hA c d H he]
    refine ⟨rfl,hA,?_⟩
    by_contra hn
    have hnz := integral_undef hn
    rw [integral_exp_neg_schurPin_of_square hA c d H he] at hnz
    exact (mul_pos (Real.exp_pos _) (div_pos Real.pi_pos hA)).ne' hnz
  have hP : Tendsto (fun n ↦ schurPinPrecision (E n)) atTop (𝓝 (schurPinPrecision G)) :=
    (((h 1).add (h (-1))).div_const 2).sub (h 0)
  have hC : Tendsto (fun n ↦ schurPinMinimum (E n)) atTop (𝓝 (schurPinMinimum G)) :=
    (h 0).sub (((((h 1).sub (h (-1))).div_const 4).pow 2).add
      (((((h Complex.I).sub (h 0)).sub hP).div_const 2).pow 2) |>.div hP (hMass G hG).2.1.ne')
  have hInt : Tendsto (fun n ↦ ∫ u, p n u) atTop (𝓝 (∫ u, q u)) := by
    simp only [p,q,fun n ↦ (hMass _ (hE n)).1,(hMass G hG).1]
    exact (Real.continuous_exp.continuousAt.tendsto.comp hC.neg).mul
      (tendsto_const_nhds.div hP (hMass G hG).2.1.ne')
  have hp n : Integrable (p n) := (hMass _ (hE n)).2.2
  have hq : Integrable q := (hMass _ hG).2.2
  have hmin : Tendsto (fun n ↦ ∫ u, min (p n u) (q u)) atTop (𝓝 (∫ u, q u)) := by
    apply tendsto_integral_of_dominated_convergence q (fun n ↦ ((hp n).inf hq).aestronglyMeasurable) hq
    · intro n
      apply ae_of_all
      intro u
      change ‖min (p n u) (q u)‖ ≤ q u
      have hpos : 0 ≤ min (p n u) (q u) := le_min (Real.exp_nonneg _) (Real.exp_nonneg _)
      rw [Real.norm_of_nonneg hpos]
      exact min_le_right _ _
    · apply ae_of_all
      intro u
      have he : Tendsto (fun n ↦ p n u) atTop (𝓝 (q u)) := Real.continuous_exp.continuousAt.tendsto.comp (h u).neg
      change Tendsto (fun n ↦ min (p n u) (q u)) atTop (𝓝 (q u))
      simpa only [min_self] using he.min (tendsto_const_nhds (x := q u))
  have hid n : (∫ u, |p n u - q u|) = (∫ u, p n u) + (∫ u, q u) - 2*(∫ u, min (p n u) (q u)) := by
    have e u : |p n u-q u| = p n u+q u-2*min (p n u) (q u) := by
      rcases le_total (p n u) (q u) with h'|h'
      · rw [min_eq_left h',abs_of_nonpos (sub_nonpos.mpr h')]; ring
      · rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]; ring
    simp_rw [e]
    rw [integral_sub (f := fun u ↦ p n u + q u) (g := fun u ↦ 2*min (p n u) (q u))
      ((hp n).add hq) (((hp n).inf hq).const_mul 2),
      integral_add (hp n) hq,integral_const_mul]
  change Tendsto (fun n ↦ ∫ u, |p n u-q u|) atTop (𝓝 0)
  simp_rw [hid]
  convert (hInt.add (tendsto_const_nhds (x := ∫ u, q u))).sub (hmin.const_mul 2) using 2
  ring

private theorem schurPin_tilt (A s : ℝ) (h : s < A) (c : ℝ) (d : ℂ) :
    ∃ (C : ℝ) (D : ℂ), ∀ u : ℂ, c + A*Complex.normSq (u+d) - s*Complex.normSq u =
      C + (A-s)*Complex.normSq (u+D) := by
  let D : ℂ := ((A/(A-s):ℝ):ℂ)*d
  refine ⟨c + A*Complex.normSq d - (A-s)*Complex.normSq D,D,?_⟩
  intro u
  simp only [D,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

/-- The weight exp(s |u|²) is allowed at every exponent strictly below
the precision of the limiting Gaussian. -/
theorem exists_tendsto_integral_exp_mul_abs_schurPin_sub_of_cost
    (E : ℕ → ℂ → ℝ) (G : ℂ → ℝ)
    (hE : ∀ n, ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, E n u = c+A*Complex.normSq (u+d))
    (hG : ∃ A > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, G u = c+A*Complex.normSq (u+d))
    (h : ∀ u, Tendsto (fun n ↦ E n u) atTop (𝓝 (G u))) :
    ∃ A > 0, A = (G 1 + G (-1))/2 - G 0 ∧ ∀ s < A,
      Tendsto (fun n ↦ ∫ u : ℂ, Real.exp (s*Complex.normSq u) *
        |Real.exp (-E n u) - Real.exp (-G u)|) atTop (𝓝 0) := by
  obtain ⟨A,hA,c,d,he⟩ := hG
  have hP := (schurPin_recover hA c d G he).1
  refine ⟨A,hA,hP.symm,?_⟩
  intro s hs
  let H (u : ℂ) := G u - s*Complex.normSq u
  let L (n : ℕ) (u : ℂ) := if s < schurPinPrecision (E n) then E n u-s*Complex.normSq u else H u
  have hPrec : Tendsto (fun n ↦ schurPinPrecision (E n)) atTop (𝓝 (schurPinPrecision G)) :=
    (((h 1).add (h (-1))).div_const 2).sub (h 0)
  rw [hP] at hPrec
  have hGood : ∀ᶠ n in atTop, s < schurPinPrecision (E n) := hPrec (Ioi_mem_nhds hs)
  have hH : ∃ a > 0, ∃ (b : ℝ) (m : ℂ), ∀ u, H u = b+a*Complex.normSq (u+m) := by
    obtain ⟨C,D,hD⟩ := schurPin_tilt A s hs c d
    exact ⟨A-s,sub_pos.mpr hs,C,D,fun u ↦ by dsimp [H]; rw [he,hD]⟩
  have hL n : ∃ a > 0, ∃ (b : ℝ) (m : ℂ), ∀ u, L n u = b+a*Complex.normSq (u+m) := by
    by_cases hn : s < schurPinPrecision (E n)
    · obtain ⟨a,ha,b,m,hm⟩ := hE n
      have hs' : s < a := (schurPin_recover ha b m (E n) hm).1 ▸ hn
      obtain ⟨C,D,hD⟩ := schurPin_tilt a s hs' b m
      exact ⟨a-s,sub_pos.mpr hs',C,D,fun u ↦ by simp only [L,ite_eq_left hn,hm,hD]⟩
    · simpa only [L,ite_eq_right hn] using hH
  have hConv (u : ℂ) : Tendsto (fun n ↦ L n u) atTop (𝓝 (H u)) :=
    ((h u).sub_const (s*Complex.normSq u)).congr' (hGood.mono fun n hn ↦ by simp [L,hn])
  apply (tendsto_integral_abs_schurPin_sub_of_cost L H hL hH hConv).congr'
  filter_upwards [hGood] with n hn
  apply integral_congr_ae
  apply ae_of_all
  intro u
  have he' (y : ℝ) : Real.exp (-(y - s*Complex.normSq u)) =
      Real.exp (s*Complex.normSq u) * Real.exp (-y) := by
    rw [show -(y-s*Complex.normSq u) = s*Complex.normSq u + -y by ring, Real.exp_add]
  simp only [L,H,ite_eq_left hn,he']
  rw [← mul_sub, abs_mul,abs_of_pos (Real.exp_pos _)]

/-- A convergent regular physical frame sequence admits Gaussian-weighted
L¹ convergence at every tilt below the continuum pin precision. -/
theorem exists_tendsto_integral_exp_mul_abs_crossoverRankTwoSchurPin_regular
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (v : ∀ n, GinibreHermitianComponent 2 → RingIncrements (l n+1))
    (x : C(unitInterval,Fin 2 → ℝ) × C(unitInterval,Fin 2 → Fin 2 → ℂ))
    (hx : Tendsto (fun n ↦ crossoverClosedTangentStatePath 2 (l n) (v n)) atTop (𝓝 x))
    {B : ℝ} (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, ∀ i, ‖ginibreFrameAnchoredPrefix (v n) i‖ ≤ B ∧
      ‖(ginibreFrameAnchoredPrefix (v n) i)⁻¹‖ ≤ B)
    (hs : ∀ r > 0, ∀ᶠ n in atTop, ∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (v n) i) ≤ r)
    (z w : ℂ) :
    ∃ A > 0, A = (crossoverSourcePositiveContinuumCost !![z,1;0,w] x +
      crossoverSourcePositiveContinuumCost !![z,-1;0,w] x)/2 -
      crossoverSourcePositiveContinuumCost !![z,0;0,w] x ∧
      ∀ s < A, Tendsto (fun n ↦ ∫ u : ℂ, Real.exp (s*Complex.normSq u) *
      |Real.exp (-crossoverSourcePositiveFiniteCost (W n) !![z,u;0,w] (v n)) -
       Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)|) atTop (𝓝 0) := by
  let Y n := crossoverClosedTangentStatePath 2 (l n) (v n)
  apply exists_tendsto_integral_exp_mul_abs_schurPin_sub_of_cost
    (fun n u ↦ crossoverSourcePositiveFiniteCost (W n) !![z,u;0,w] (v n))
    (fun u ↦ crossoverSourcePositiveContinuumCost !![z,u;0,w] x)
  · intro n
    obtain ⟨A,a,b,hA,hE⟩ := exists_crossoverSourcePositiveFiniteCost_rankTwo_gaussian (hW n) (v n)
    exact ⟨A,hA,_,_,(hE z w).1⟩
  · obtain ⟨A,m,V,hA,_,hE,_⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
    exact ⟨A,hA,_,_,hE z w⟩
  intro u
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![z,u;0,w]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hApprox⟩ := exists_eventually_crossoverSourcePositiveFiniteCost_sub_le_on_compact
    (insert x (range Y)) hx.isCompact_insert_range T hB (half_pos hε)
  have hc := (continuous_crossoverSourcePositiveContinuumCost T).continuousAt.tendsto.comp hx
  have ht := Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)
  filter_upwards [hL.eventually hApprox, hp, hs r hr, ht] with n hn hpn hsn htn
  apply (dist_triangle _ (crossoverSourcePositiveContinuumCost T (Y n)) _).trans_lt
  have e := hn (hW n) (v n) (mem_insert_of_mem _ (mem_range_self n))
    (fun i ↦ (hpn i).1) (fun i ↦ (hpn i).2) hsn
  rw [Real.dist_eq] at htn ⊢
  change |crossoverSourcePositiveContinuumCost T (Y n) - crossoverSourcePositiveContinuumCost T x| < ε/2 at htn
  change |crossoverSourcePositiveFiniteCost (W n) T (v n) - crossoverSourcePositiveContinuumCost T (Y n)| ≤ ε/2 at e
  change |crossoverSourcePositiveFiniteCost (W n) T (v n) - crossoverSourcePositiveContinuumCost T (Y n)| +
      dist (crossoverSourcePositiveContinuumCost T (Y n)) (crossoverSourcePositiveContinuumCost T x) < ε
  rw [Real.dist_eq]
  linarith

/-- L¹ convergence of the unnormalized positive pin densities along a
convergent sequence of regular physical frames. -/
theorem tendsto_integral_abs_crossoverRankTwoSchurPin_regular
    (l : ℕ → ℕ) (hL : Tendsto l atTop atTop) (W : ℕ → ℝ) (hW : ∀ n, 0 < W n)
    (v : ∀ n, GinibreHermitianComponent 2 → RingIncrements (l n+1))
    (x : C(unitInterval,Fin 2 → ℝ) × C(unitInterval,Fin 2 → Fin 2 → ℂ))
    (hx : Tendsto (fun n ↦ crossoverClosedTangentStatePath 2 (l n) (v n)) atTop (𝓝 x))
    {B : ℝ} (hB : 0 < B)
    (hp : ∀ᶠ n in atTop, ∀ i, ‖ginibreFrameAnchoredPrefix (v n) i‖ ≤ B ∧
      ‖(ginibreFrameAnchoredPrefix (v n) i)⁻¹‖ ≤ B)
    (hs : ∀ r > 0, ∀ᶠ n in atTop, ∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (v n) i) ≤ r)
    (z w : ℂ) :
    Tendsto (fun n ↦ ∫ u : ℂ, |Real.exp (-crossoverSourcePositiveFiniteCost (W n) !![z,u;0,w] (v n)) -
      Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)|) atTop (𝓝 0) := by
  obtain ⟨A,hA,_,h⟩ := exists_tendsto_integral_exp_mul_abs_crossoverRankTwoSchurPin_regular
    l hL W hW v x hx hB hp hs z w
  simpa using h 0 hA

end NHBandPoisson
