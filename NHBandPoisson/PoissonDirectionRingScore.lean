module

public import NHBandPoisson.PoissonDirectionRingEnergy

/-! The exponential moment and centered score bounds for the inhomogeneous
ring energy. They use Haar translations within the increment hyperplane. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

noncomputable def gibbsWeight (q : Fin ℓ → ℝ) (W : ℝ) (H : RingIncrements ℓ → ℝ)
    (y : RingIncrements ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y))

theorem measurable_gibbsWeight (q : Fin ℓ → ℝ) (W : ℝ) {H : RingIncrements ℓ → ℝ}
    (hH : Measurable H) : Measurable (gibbsWeight q W H) := by
  have he := (continuous_periodicEnergy q).measurable.comp
    (measurable_subtype_coe : Measurable (fun y : RingIncrements ℓ ↦ y.val))
  exact ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp ((he.const_mul (-W)).add hH))

/-- The unnormalized moment estimate for the score in any direction on the
zero-sum subspace. The shift of the log prefactor is controlled in the ℓ¹ norm. -/
theorem score_weighted_lintegral_le {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1) (hW : 0 ≤ W)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (v : RingIncrements ℓ) (a : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y +
      W * a * (∑ i, v.val i * periodicScore q y.val i))) ∂μ) ≤
      ENNReal.ofReal (Real.exp (L * |a| * (∑ i, |v.val i|) +
        7 * W * a ^ 2 * (∑ i, v.val i ^ 2))) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let z : RingIncrements ℓ := (-a) • v
  let B := L * |a| * (∑ i, |v.val i|) + 7 * W * a ^ 2 * (∑ i, v.val i ^ 2)
  have hstep (y : RingIncrements ℓ) :
      -W * periodicEnergy q y.val + H y + W * a * (∑ i, v.val i * periodicScore q y.val i) ≤
        B + (-W * periodicEnergy q (y + z).val + H (y + z)) := by
    have hy := periodicEnergy_taylor_upper hq₀ hq₁ y.val z.val
    have hshift : (fun i ↦ y.val i + z.val i) = (y + z).val := rfl
    rw [hshift] at hy
    have hlin :
        (∑ i, z.val i * periodicScore q y.val i) =
          -a * ∑ i, v.val i * periodicScore q y.val i := by
      simp_rw [z, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    have hsq : (∑ i, z.val i ^ 2) = a ^ 2 * ∑ i, v.val i ^ 2 := by
      simp_rw [z, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, Finset.mul_sum]
    rw [hlin, hsq] at hy
    have hHp := hLip y (y + z)
    have hdiff (i : Fin ℓ) : y.val i - (y + z).val i = a * v.val i := by
      change y.val i - (y.val i + (-a) * v.val i) = _
      ring
    simp_rw [hdiff, abs_mul, ← Finset.mul_sum, ← mul_assoc] at hHp
    dsimp only [B]
    nlinarith only [hHp, mul_le_mul_of_nonneg_left hy hW]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp B) * gibbsWeight q W H (y + z) ∂μ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (Real.exp _) ≤ ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp _)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg B), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hstep y))
    _ = _ := by
      have hm : Measurable (fun y : RingIncrements ℓ ↦ gibbsWeight q W H (y + z)) :=
        (measurable_gibbsWeight q W hH).comp (measurable_id.add_const z)
      rw [lintegral_const_mul _ hm, lintegral_add_right_eq_self]

/-- The directional derivative of the ring energy on its increment subspace. -/
noncomputable def scoreAlong (q : Fin ℓ → ℝ) (v y : RingIncrements ℓ) : ℝ :=
  ∑ i, v.val i * periodicScore q y.val i

theorem measurable_scoreAlong (q : Fin ℓ → ℝ) (v : RingIncrements ℓ) :
    Measurable (scoreAlong q v) := by
  have h : Measurable (fun y : RingIncrements ℓ ↦ y.val) := measurable_subtype_coe
  unfold scoreAlong
  apply Finset.measurable_sum
  intro i _
  have hcoord (j : Fin ℓ) : Measurable (fun y : RingIncrements ℓ ↦ y.val j) :=
    (measurable_pi_apply j).comp h
  have hr (b : ℝ) (f g : RingIncrements ℓ → ℝ) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun y ↦ bondResponse b (Real.exp (f y)) (Real.exp (g y))) := by
    let E (y : RingIncrements ℓ) := Real.exp (f y)
    let G (y : RingIncrements ℓ) := Real.exp (g y)
    have hE : Measurable E := Real.continuous_exp.measurable.comp hf
    have hG : Measurable G := Real.continuous_exp.measurable.comp hg
    have hden : Measurable (fun y ↦ 1 + E y + G y) := (measurable_const.add hE).add hG
    exact (hE.div hden).mul (measurable_const.sub (measurable_const.div hden))
  unfold periodicScore
  exact ((hr _ _ _ (hcoord i) (hcoord ((finRotate ℓ).symm i)).neg).sub
    (hr _ _ _ (hcoord i).neg (hcoord (finRotate ℓ i)))).const_mul _

theorem scoreAlong_neg (q : Fin ℓ → ℝ) (v y : RingIncrements ℓ) :
    scoreAlong q (-v) y = -scoreAlong q v y := by
  simp only [scoreAlong, Submodule.coe_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Exponential one-sided bound before optimizing the tilting parameter. -/
theorem gibbs_score_upperTail_le_of_tilt {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (hW : 0 ≤ W) (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (v : RingIncrements ℓ) (s a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ y in {y | s ≤ scoreAlong q v y}, gibbsWeight q W H y ∂μ) ≤
      ENNReal.ofReal (Real.exp (L * a * (∑ i, |v.val i|) +
        7 * W * a ^ 2 * (∑ i, v.val i ^ 2) - W * a * s)) *
        ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let B := L * a * (∑ i, |v.val i|) + 7 * W * a ^ 2 * (∑ i, v.val i ^ 2)
  let C := ENNReal.ofReal (Real.exp (-(W * a * s)))
  let T (y : RingIncrements ℓ) :=
    ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y + W * a * scoreAlong q v y))
  have hE := (continuous_periodicEnergy q).measurable.comp
    (measurable_subtype_coe : Measurable (fun y : RingIncrements ℓ ↦ y.val))
  have hT : Measurable T := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      (((hE.const_mul (-W)).add hH).add ((measurable_scoreAlong q v).const_mul (W * a))))
  have hmoment : (∫⁻ y, T y ∂μ) ≤ ENNReal.ofReal (Real.exp B) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
    simpa only [T, B, scoreAlong, abs_of_nonneg ha] using
      score_weighted_lintegral_le hq₀ hq₁ hW μ hH hLip v a
  calc
    _ ≤ ∫⁻ y in {y | s ≤ scoreAlong q v y}, C * T y ∂μ := by
      apply setLIntegral_mono (measurable_const.mul hT)
      intro y hy
      have hh := mul_le_mul_of_nonneg_left (show s ≤ scoreAlong q v y from hy) (mul_nonneg hW ha)
      change ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y)) ≤
        ENNReal.ofReal (Real.exp (-(W * a * s))) *
          ENNReal.ofReal (Real.exp (-W * periodicEnergy q y.val + H y + W * a * scoreAlong q v y))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    _ ≤ ∫⁻ y, C * T y ∂μ := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := μ) (f := fun y ↦ C * T y)
          (Set.subset_univ {y | s ≤ scoreAlong q v y}))
    _ = C * ∫⁻ y, T y ∂μ := lintegral_const_mul C hT
    _ ≤ C * (ENNReal.ofReal (Real.exp B) * ∫⁻ y, gibbsWeight q W H y ∂μ) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc]
      unfold C B
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring

/-- Optimized one-sided Gibbs estimate in a nonzero direction. -/
theorem gibbs_score_upperTail_le {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (hW : 0 < W) (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (v : RingIncrements ℓ) (hQ : 0 < ∑ i, v.val i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ y in {y | L * (∑ i, |v.val i|) / W +
        Real.sqrt (28 * (∑ i, v.val i ^ 2) * u / W) ≤ scoreAlong q v y},
        gibbsWeight q W H y ∂μ) ≤
      ENNReal.ofReal (Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let Q : ℝ := ∑ i, v.val i ^ 2
  let P : ℝ := L * ∑ i, |v.val i|
  let a := Real.sqrt (u / (7 * W * Q))
  have hQ' : 0 < Q := hQ
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hr : 0 < 7 * W * Q := by positivity
  have ha₂ : a ^ 2 = u / (7 * W * Q) := Real.sq_sqrt (div_nonneg hu hr.le)
  have hua : 7 * W * a ^ 2 * Q = u := by
    rw [ha₂]
    field_simp [hQ'.ne']
  have hs : Real.sqrt (28 * Q * u / W) = 14 * Q * a := by
    have he : 28 * Q * u / W = (14 * Q * a) ^ 2 := by
      rw [mul_pow, ha₂]
      field_simp
      ring
    rw [he, Real.sqrt_sq (by positivity)]
  have he : L * a * (∑ i, |v.val i|) + 7 * W * a ^ 2 * Q -
      W * a * (P / W + Real.sqrt (28 * Q * u / W)) = -u := by
    rw [hs]
    have hp : W * a * (P / W) = a * P := by field_simp
    rw [mul_add, hp]
    dsimp only [P]
    nlinarith only [hua]
  have h := gibbs_score_upperTail_le_of_tilt hq₀ hq₁ hW.le μ hH hLip v
    (P / W + Real.sqrt (28 * Q * u / W)) a ha
  change _ ≤ ENNReal.ofReal (Real.exp (L * a * (∑ i, |v.val i|) + 7 * W * a ^ 2 * Q -
      W * a * (P / W + Real.sqrt (28 * Q * u / W)))) * _ at h
  rw [he] at h
  exact h

/-- Two-sided version of the optimized directional score bound. -/
theorem gibbs_score_absTail_le {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (hW : 0 < W) (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (v : RingIncrements ℓ) (hQ : 0 < ∑ i, v.val i ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ y in {y | L * (∑ i, |v.val i|) / W +
        Real.sqrt (28 * (∑ i, v.val i ^ 2) * u / W) < |scoreAlong q v y|},
        gibbsWeight q W H y ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let s := L * (∑ i, |v.val i|) / W + Real.sqrt (28 * (∑ i, v.val i ^ 2) * u / W)
  let A : Set (RingIncrements ℓ) := {y | s ≤ scoreAlong q v y}
  let B : Set (RingIncrements ℓ) := {y | s ≤ scoreAlong q (-v) y}
  let Z := ∫⁻ y, gibbsWeight q W H y ∂μ
  let c := ENNReal.ofReal (Real.exp (-u))
  have hA : (∫⁻ y in A, gibbsWeight q W H y ∂μ) ≤ c * Z :=
    gibbs_score_upperTail_le hq₀ hq₁ hW μ hH hLip v hQ hu
  have hQ' : 0 < ∑ i, (-v).val i ^ 2 := by
    simpa only [Submodule.coe_neg, Pi.neg_apply, neg_sq] using hQ
  have hB : (∫⁻ y in B, gibbsWeight q W H y ∂μ) ≤ c * Z := by
    simpa only [B, s, c, Z, Submodule.coe_neg, Pi.neg_apply, neg_sq, abs_neg] using
      gibbs_score_upperTail_le hq₀ hq₁ hW μ hH hLip (-v) hQ' hu
  have hset : {y | s < |scoreAlong q v y|} ⊆ A ∪ B := by
    intro y hy
    rcases le_or_gt 0 (scoreAlong q v y) with h | h
    · left
      exact (show s < |scoreAlong q v y| from hy).trans_eq (abs_of_nonneg h) |>.le
    · right
      change s ≤ scoreAlong q (-v) y
      rw [scoreAlong_neg]
      exact (show s < |scoreAlong q v y| from hy).trans_eq (abs_of_neg h) |>.le
  calc
    _ ≤ ∫⁻ y in A ∪ B, gibbsWeight q W H y ∂μ := lintegral_mono_set hset
    _ ≤ (∫⁻ y in A, gibbsWeight q W H y ∂μ) + ∫⁻ y in B, gibbsWeight q W H y ∂μ :=
      lintegral_union_le _ _ _
    _ ≤ c * Z + c * Z := add_le_add hA hB
    _ = _ := by
      rw [← add_mul]
      unfold c Z
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), ← two_mul]

theorem scoreAlong_centeredCoordinateDirection (q : Fin ℓ → ℝ) (j : Fin ℓ)
    (y : RingIncrements ℓ) :
    scoreAlong q (centeredCoordinateDirection j) y =
      periodicScore q y.val j - (∑ i, periodicScore q y.val i) / (ℓ : ℝ) := by
  unfold scoreAlong centeredCoordinateDirection
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  ring

noncomputable def centeredPeriodicScore (q : Fin ℓ → ℝ) (y : RingIncrements ℓ)
    (j : Fin ℓ) : ℝ :=
  periodicScore q y.val j - (∑ i, periodicScore q y.val i) / (ℓ : ℝ)

theorem gibbs_centeredScore_absTail_le {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (hW : 0 < W) (hL : 0 ≤ L) (hℓ : 2 ≤ ℓ)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    (j : Fin ℓ) {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ y in {y | 2 * L / W + Real.sqrt (28 * u / W) < |centeredPeriodicScore q y j|},
      gibbsWeight q W H y ∂μ) ≤
      ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let v := centeredCoordinateDirection j
  have hℓ' : 1 < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
  have hv₂ := centeredCoordinateDirection_sum_sq j
  have hQ : 0 < ∑ i, v.val i ^ 2 := by
    change 0 < ∑ i, (centeredCoordinateDirection j).val i ^ 2
    rw [hv₂, sub_pos]
    exact (inv_lt_one_of_one_lt₀ hℓ')
  have hQ' : (∑ i, v.val i ^ 2) ≤ 1 := by
    change (∑ i, (centeredCoordinateDirection j).val i ^ 2) ≤ 1
    rw [hv₂]
    exact sub_le_self _ (by positivity)
  have h₁ : L * (∑ i, |v.val i|) / W ≤ 2 * L / W := by
    apply div_le_div_of_nonneg_right _ hW.le
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (centeredCoordinateDirection_sum_abs_le j) hL
  have h₂ : Real.sqrt (28 * (∑ i, v.val i ^ 2) * u / W) ≤ Real.sqrt (28 * u / W) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hW.le
    calc
      _ ≤ 28 * 1 * u := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQ' (by norm_num)) hu
      _ = _ := by ring
  have ht := gibbs_score_absTail_le hq₀ hq₁ hW μ hH hLip v hQ hu
  refine le_trans (lintegral_mono_set ?_) ht
  intro y hy
  have he : scoreAlong q v y = centeredPeriodicScore q y j :=
    scoreAlong_centeredCoordinateDirection q j y
  change _ < |scoreAlong q v y|
  rw [he]
  exact (add_le_add h₁ h₂).trans_lt hy

/-- The union bound for all projected scores on the ring. -/
theorem gibbs_centeredScore_maxTail_le {q : Fin ℓ → ℝ} {W L : ℝ} (hq₀ : ∀ i, 0 ≤ q i) (hq₁ : ∀ i,q i ≤ 1)
    (hW : 0 < W) (hL : 0 ≤ L) (hℓ : 2 ≤ ℓ)
    (μ : Measure (RingIncrements ℓ)) [IsAddRightInvariant μ]
    {H : RingIncrements ℓ → ℝ} (hH : Measurable H)
    (hLip : ∀ y z, H y - H z ≤ L * ∑ i, |y.val i - z.val i|)
    {u : ℝ} (hu : 0 ≤ u) :
    (∫⁻ y in {y | ∃ j, 2 * L / W + Real.sqrt (28 * u / W) < |centeredPeriodicScore q y j|},
      gibbsWeight q W H y ∂μ) ≤
      (ℓ : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, gibbsWeight q W H y ∂μ := by
  let A (j : Fin ℓ) := {y | 2 * L / W + Real.sqrt (28 * u / W) < |centeredPeriodicScore q y j|}
  let F := gibbsWeight q W H
  let c := ENNReal.ofReal (2 * Real.exp (-u)) * ∫⁻ y, F y ∂μ
  have he : {y | ∃ j, 2 * L / W + Real.sqrt (28 * u / W) < |centeredPeriodicScore q y j|} =
      ⋃ j, A j := by
    ext y
    rw [Set.mem_iUnion]
    rfl
  rw [he]
  calc
    _ ≤ ∑' j, ∫⁻ y in A j, F y ∂μ := lintegral_iUnion_le A F
    _ ≤ ∑' _j : Fin ℓ, c := ENNReal.tsum_le_tsum
      (fun j ↦ gibbs_centeredScore_absTail_le hq₀ hq₁ hW hL hℓ μ hH hLip j hu)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold c
      rw [mul_assoc]

end NHBandPoisson.DirectionRing

