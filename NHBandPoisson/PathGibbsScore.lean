module

public import NHBandPoisson.PathPotentialCoordinate
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Gibbs score concentration with independent path increments. -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem measurable_openPathPotential {n : ℕ} (q : Fin (n+1) → ℝ) :
    Measurable (openPathPotential q) := by
  have hR (b : Fin (n+1)) : Measurable (fun x : Fin n → ℝ ↦ openPathVertexRatio x b) := by
    have hl (i : Fin n) : Measurable (fun x : Fin n → ℝ ↦
        if i.succ = b then Real.exp (-x i) else 0) := by
      split
      · exact Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg
      · exact measurable_const
    have hr (i : Fin n) : Measurable (fun x : Fin n → ℝ ↦
        if i.castSucc = b then Real.exp (x i) else 0) := by
      split
      · exact Real.continuous_exp.measurable.comp (measurable_pi_apply i)
      · exact measurable_const
    exact (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ hl i)).add
      (Finset.measurable_sum _ fun i _ ↦ hr i)
  unfold openPathPotential
  apply Finset.measurable_sum
  intro b _
  exact (Real.measurable_log.comp ((hR b).div_const 3)).add
    (((measurable_const.div (hR b)).sub_const 1).const_mul (q b))

theorem measurable_openPathEdgeScore {n : ℕ} (q : Fin (n+1) → ℝ) (i : Fin n) :
    Measurable (fun x ↦ openPathEdgeScore q x i) := by
  have hl : Measurable (fun x : Fin n → ℝ ↦ openPathLeftNeighborRatio x i) := by
    simp only [openPathLeftNeighborRatio]
    split
    · exact Real.continuous_exp.measurable.comp (measurable_pi_apply _).neg
    · exact measurable_const
  have hr : Measurable (fun x : Fin n → ℝ ↦ openPathRightNeighborRatio x i) := by
    simp only [openPathRightNeighborRatio]
    split
    · exact Real.continuous_exp.measurable.comp (measurable_pi_apply _)
    · exact measurable_const
  have hm {a b : (Fin n → ℝ) → ℝ} (ha : Measurable a) (hb : Measurable b) (p : ℝ) :
      Measurable (fun x ↦ bondResponse p (a x) (b x)) := by
    have hD : Measurable (fun x ↦ 1 + a x + b x) := (ha.const_add 1).add hb
    exact (ha.div hD).mul (measurable_const.sub (measurable_const.div hD))
  exact (hm (Real.continuous_exp.measurable.comp (measurable_pi_apply i)) hl _).sub
    (hm (Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg) hr _)

noncomputable def openPathGibbsWeight {n : ℕ} (q : Fin (n+1) → ℝ) (W : ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W * openPathPotential q x + H x))

theorem measurable_openPathGibbsWeight {n : ℕ} (q : Fin (n+1) → ℝ) (W : ℝ)
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) :
    Measurable (openPathGibbsWeight q W H) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (((measurable_openPathPotential q).const_mul (-W)).add hH))

theorem openPathGibbs_tilt_le {n : ℕ} {q : Fin (n+1) → ℝ}
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 ≤ W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) (i : Fin n)
    (hLip : ∀ x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp
      (-W * openPathPotential q x + H x + W * a * openPathEdgeScore q x i)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (L * |a| + 11 * W * a^2)) *
        ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  let B := L * |a| + 11 * W * a^2
  let z : Fin n → ℝ := Pi.single i (-a)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp B) * openPathGibbsWeight q W H (x+z) ∂μ := by
      apply lintegral_mono
      intro x
      have ht := openPathPotential_coordinate_taylor_upper q hq₀ hq₁ x i (-a)
      have hh := hLip x (-a)
      simp only [openPathCoordinateShift, abs_neg, neg_sq] at ht hh
      change openPathPotential q (x+z) ≤ _ at ht
      change H x - H (x+z) ≤ _ at hh
      unfold openPathGibbsWeight
      change ENNReal.ofReal (Real.exp _) ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp _)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg B), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left ht hW, hh]
    _ = _ := by
      have hm : Measurable (fun x ↦ openPathGibbsWeight q W H (x+z)) :=
        (measurable_openPathGibbsWeight q W hH).comp (measurable_id.add_const z)
      rw [lintegral_const_mul _ hm, lintegral_add_right_eq_self]

theorem openPathGibbs_signedTail_le_of_tilt {n : ℕ} {q : Fin (n+1) → ℝ}
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 ≤ W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) (i : Fin n)
    (hLip : ∀ x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|)
    {e : ℝ} (he : |e| = 1) (s a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ x in {x | s ≤ e * openPathEdgeScore q x i}, openPathGibbsWeight q W H x ∂μ) ≤
      ENNReal.ofReal (Real.exp (L*a+11*W*a^2-W*a*s)) *
        ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  let C := ENNReal.ofReal (Real.exp (-(W*a*s)))
  let T (x : Fin n → ℝ) := ENNReal.ofReal (Real.exp
    (-W * openPathPotential q x + H x + W * (a*e) * openPathEdgeScore q x i))
  have hm : Measurable T := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    ((((measurable_openPathPotential q).const_mul (-W)).add hH).add
      ((measurable_openPathEdgeScore q i).const_mul (W*(a*e)))))
  have he₂ : e^2 = 1 := by rw [← sq_abs, he, one_pow]
  have ht : (∫⁻ x, T x ∂μ) ≤ ENNReal.ofReal (Real.exp (L*a+11*W*a^2)) *
      ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
    simpa only [T, abs_mul, he, mul_one, abs_of_nonneg ha, mul_pow, he₂] using
      openPathGibbs_tilt_le hq₀ hq₁ hW μ hH i hLip (a*e)
  calc
    _ ≤ ∫⁻ x in {x | s ≤ e * openPathEdgeScore q x i}, C * T x ∂μ := by
      apply setLIntegral_mono (measurable_const.mul hm)
      intro x hx
      have hh := mul_le_mul_of_nonneg_left
        (show s ≤ e * openPathEdgeScore q x i from hx) (mul_nonneg hW ha)
      change ENNReal.ofReal (Real.exp _) ≤
        ENNReal.ofReal (Real.exp (-(W*a*s))) * ENNReal.ofReal (Real.exp _)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hh]))
    _ ≤ ∫⁻ x, C * T x ∂μ := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := μ) (f := fun x ↦ C * T x) (Set.subset_univ _))
    _ = C * ∫⁻ x, T x ∂μ := lintegral_const_mul C hm
    _ ≤ C * (ENNReal.ofReal (Real.exp (L*a+11*W*a^2)) *
        ∫⁻ x, openPathGibbsWeight q W H x ∂μ) := by gcongr
    _ = _ := by
      unfold C
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring

theorem openPathGibbs_signedTail_le {n : ℕ} {q : Fin (n+1) → ℝ}
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 < W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) (i : Fin n)
    (hLip : ∀ x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|)
    {e u : ℝ} (he : |e| = 1) (hu : 0 ≤ u) :
    (∫⁻ x in {x | L/W + Real.sqrt (44*u/W) ≤ e * openPathEdgeScore q x i},
      openPathGibbsWeight q W H x ∂μ) ≤
        ENNReal.ofReal (Real.exp (-u)) * ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  let a := Real.sqrt (u/(11*W))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2 = u/(11*W) := Real.sq_sqrt (by positivity)
  have hua : 11*W*a^2 = u := by rw [ha₂]; field_simp
  have hs : Real.sqrt (44*u/W) = 22*a := by
    have h : 44*u/W = (22*a)^2 := by rw [mul_pow, ha₂]; field_simp; ring
    rw [h, Real.sqrt_sq (by positivity)]
  have h : L*a+11*W*a^2-W*a*(L/W + Real.sqrt (44*u/W)) = -u := by
    rw [hs, mul_add, show W*a*(L/W) = L*a by field_simp]
    nlinarith only [hua]
  simpa only [h] using
    openPathGibbs_signedTail_le_of_tilt hq₀ hq₁ hW.le μ hH i hLip he
      (L/W + Real.sqrt (44*u/W)) a ha

theorem openPathGibbs_absTail_le {n : ℕ} {q : Fin (n+1) → ℝ}
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 < W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) (i : Fin n)
    (hLip : ∀ x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ x in {x | L/W + Real.sqrt (44*u/W) < |openPathEdgeScore q x i|},
      openPathGibbsWeight q W H x ∂μ) ≤
        ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  let s := L/W + Real.sqrt (44*u/W)
  let A : Set (Fin n → ℝ) := {x | s ≤ openPathEdgeScore q x i}
  let B : Set (Fin n → ℝ) := {x | s ≤ -openPathEdgeScore q x i}
  let Z := ∫⁻ x, openPathGibbsWeight q W H x ∂μ
  let c := ENNReal.ofReal (Real.exp (-u))
  have hA : (∫⁻ x in A, openPathGibbsWeight q W H x ∂μ) ≤ c*Z := by
    simpa only [A, s, Z, c, one_mul] using
      openPathGibbs_signedTail_le hq₀ hq₁ hW μ hH i hLip (e := 1) (by norm_num) hu
  have hB : (∫⁻ x in B, openPathGibbsWeight q W H x ∂μ) ≤ c*Z := by
    simpa only [B, s, Z, c, neg_one_mul] using
      openPathGibbs_signedTail_le hq₀ hq₁ hW μ hH i hLip (e := -1) (by norm_num) hu
  calc
    _ ≤ ∫⁻ x in A ∪ B, openPathGibbsWeight q W H x ∂μ := by
      apply lintegral_mono_set
      intro x hx
      have hx' : s < |openPathEdgeScore q x i| := hx
      rcases le_or_gt 0 (openPathEdgeScore q x i) with hh | hh
      · exact Or.inl ((hx'.trans_eq (abs_of_nonneg hh)).le)
      · exact Or.inr ((hx'.trans_eq (abs_of_neg hh)).le)
    _ ≤ (∫⁻ x in A, openPathGibbsWeight q W H x ∂μ) +
        ∫⁻ x in B, openPathGibbsWeight q W H x ∂μ := lintegral_union_le _ _ _
    _ ≤ c*Z+c*Z := add_le_add hA hB
    _ = _ := by
      rw [← add_mul]
      unfold c Z
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]

/-- Simultaneous score bound for all the path bonds. -/
theorem openPathGibbs_anyTail_le {n : ℕ} {q : Fin (n+1) → ℝ}
    (hq₀ : ∀ b, 0 ≤ q b) (hq₁ : ∀ b, q b ≤ 1) {W L : ℝ} (hW : 0 < W)
    (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ]
    {H : (Fin n → ℝ) → ℝ} (hH : Measurable H)
    (hLip : ∀ i x a, H x - H (openPathCoordinateShift x i a) ≤ L * |a|)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ x in {x | ∃ i, L/W + Real.sqrt (44*u/W) < |openPathEdgeScore q x i|},
      openPathGibbsWeight q W H x ∂μ) ≤
        n * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ x, openPathGibbsWeight q W H x ∂μ := by
  let A (i : Fin n) : Set (Fin n → ℝ) :=
    {x | L/W + Real.sqrt (44*u/W) < |openPathEdgeScore q x i|}
  let F := openPathGibbsWeight q W H
  let c := ENNReal.ofReal (2 * Real.exp (-u))
  have h : {x | ∃ i, L/W + Real.sqrt (44*u/W) < |openPathEdgeScore q x i|} =
      ⋃ i, A i := by ext x; simp [A]
  calc
    _ = ∫⁻ x in ⋃ i, A i, F x ∂μ := by rw [h]
    _ ≤ ∑' i, ∫⁻ x in A i, F x ∂μ := lintegral_iUnion_le A F
    _ ≤ ∑' _ : Fin n, c * ∫⁻ x, F x ∂μ := ENNReal.tsum_le_tsum fun i ↦
      openPathGibbs_absTail_le hq₀ hq₁ hW μ hH i (hLip i) hu
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end NHBandPoisson
