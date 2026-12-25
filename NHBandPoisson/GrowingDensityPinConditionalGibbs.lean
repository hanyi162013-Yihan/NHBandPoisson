module

public import NHBandPoisson.GrowingDensityPinScoreMargin
public import NHBandPoisson.GrowingDensityPinPartition
public import NHBandPoisson.PathGibbsFiniteness

/-! The small-score event controls the partition derivative uniformly in
the missing-direction coordinate. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem measurable_growingDensityIncrementTilt {n : ℕ} (r : Fin (n+1)) (q : ℝ) :
    Measurable (growingDensityIncrementTilt r q) := by
  have hL : Measurable (fun y : Fin n → ℝ ↦ openPathVertexLeft y r) := by
    unfold openPathVertexLeft
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    split
    · exact Real.continuous_exp.measurable.comp (measurable_pi_apply i).neg
    · exact measurable_const
  have hR : Measurable (fun y : Fin n → ℝ ↦ openPathVertexRight y r) := by
    unfold openPathVertexRight
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    split
    · exact Real.continuous_exp.measurable.comp (measurable_pi_apply i)
    · exact measurable_const
  exact measurable_const.div ((hL.const_add 1).add hR)

theorem growingDensityPin_withDensity_exp_eq {n : ℕ} (r : Fin (n+1)) (q u W : ℝ)
    (μ : Measure (Fin n → ℝ)) {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) :
    (μ.withDensity (openPathGibbsWeight (fun _ ↦ q) W H)).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (u*W*growingDensityIncrementTilt r q y))) =
      ENNReal.ofReal (Real.exp (W*u*q)) •
        μ.withDensity (openPathGibbsWeight (growingDensityPinEnergyCoefficient r q u) W H) := by
  have hExp : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (u*W*growingDensityIncrementTilt r q y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_growingDensityIncrementTilt r q).const_mul (u*W)))
  rw [← withDensity_mul μ (measurable_openPathGibbsWeight (fun _ ↦ q) W hH) hExp,
    ← withDensity_smul _ (measurable_openPathGibbsWeight _ W hH)]
  congr 1
  funext y
  change ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _) =
    ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← Real.exp_add, growingDensityPinPotential_eq]
  congr 2
  ring

private theorem growingDensityPin_smallBadSet_average {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : c ≤ 1) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 3)
    (hBad : ν.real {y | 1-c < f y} ≤ c/6 * ν.real univ) :
    ∫ y, f y ∂ν ≤ (1-c/2)*ν.real univ := by
  let A := {y | 1-c < f y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hI : Integrable f ν := by
    refine (integrable_const (3:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    simpa only [Real.norm_of_nonneg (hf₀ y)] using hf₁ y
  have hInd : Integrable (A.indicator (fun _ ↦ (3:ℝ))) ν := (integrable_const _).indicator hA
  calc
    _ ≤ ∫ y, (1-c) + A.indicator (fun _ ↦ (3:ℝ)) y ∂ν := by
      apply integral_mono hI ((integrable_const _).add hInd)
      intro y
      change f y ≤ (1-c) + A.indicator (fun _ ↦ (3:ℝ)) y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        linarith only [hf₁ y, hc]
      · rw [indicator_of_notMem hy, add_zero]
        exact le_of_not_gt hy
    _ = (1-c)*ν.real univ + 3*ν.real A := by
      rw [integral_add (integrable_const _) hInd, integral_const, integral_indicator hA,
        setIntegral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by linarith only [hBad]

/-- Part of Step 2 of the growing-width density proof. A small exponential
score tail gives the margin needed for the Beta partition-ratio argument. -/
theorem exists_growingDensityPin_partitionMargin {δ L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ q ∈ Icc 0 (1-δ), ∀ W ≥ W₀, (n:ℝ)*(2*Real.exp (-η*W)) ≤ c/6 →
      ∀ (μ : Measure (Fin n → ℝ)) [IsAddRightInvariant μ],
      ∀ H : (Fin n → ℝ) → ℝ, Measurable H →
      (∀ i y a, H y-H (openPathCoordinateShift y i a) ≤ L*|a|) →
      ∀ [IsFiniteMeasure (μ.withDensity (openPathGibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          let base := μ.withDensity (openPathGibbsWeight (fun _ ↦ q) W H)
          let t := growingDensityIncrementTilt r q
          (1-u)*(∫ y, t y*Real.exp (u*W*t y) ∂base) ≤
            (1-c/2)*growingDensityPinPartition base W t u := by
  obtain ⟨d, ε, c, hε, hc, hc₁, hMargin⟩ := exists_growingDensityPin_margin_of_small_scores hδ hδ'
  let η : ℝ := ε^2/176
  let W₀ : ℝ := 1+2*L/ε
  have hη : 0 < η := by dsimp [η]; positivity
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  refine ⟨d, c, η, W₀, hc, hc₁, hη, hW₀, ?_⟩
  intro n r hr q hq W hW hSize μ hμ H hH hLip hBase u hu base t
  have hu' : u ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hu
  have hWp : 0 < W := hW₀.trans_le hW
  have hDrift : L/W ≤ ε/2 := by
    apply (div_le_iff₀ hWp).mpr
    have hW' : 2*L/ε ≤ W := by unfold W₀ at hW; linarith
    have he := (div_le_iff₀ hε).mp hW'
    linarith
  have hRoot : Real.sqrt (44*(η*W)/W) = ε/2 := by
    have he : 44*(η*W)/W = (ε/2)^2 := by unfold η; field_simp [hWp.ne']; ring
    rw [he, Real.sqrt_sq (by positivity)]
  let Q := growingDensityPinEnergyCoefficient r q u
  let A : Set (Fin n → ℝ) := {y | 1-c < (1-u)*t y}
  have ht : Measurable t := measurable_growingDensityIncrementTilt r q
  have hA : MeasurableSet A := measurableSet_lt measurable_const (ht.const_mul (1-u))
  have hSet : A ⊆ {y | ∃ i, L/W+Real.sqrt (44*(η*W)/W) < |openPathEdgeScore Q y i|} := by
    intro y hy
    by_contra hScore
    have hGood (i : Fin n) : |openPathEdgeScore Q y i| ≤ ε := by
      have hi : |openPathEdgeScore Q y i| ≤ L/W + Real.sqrt (44*(η*W)/W) :=
        le_of_not_gt (fun hh ↦ hScore ⟨i, hh⟩)
      exact hi.trans (by linarith [hRoot])
    have hm := hMargin r hr y hq hu' hGood
    rw [growingDensityPinVertexMargin_eq] at hm
    change 1-c < (1-u)*t y at hy
    linarith only [hy, hm]
  have hQ (j : Fin (n+1)) := growingDensityPinEnergyCoefficient_mem_Icc r j hq hu'
  have hTail := (lintegral_mono_set (f := openPathGibbsWeight Q W H) hSet).trans
    (openPathGibbs_anyTail_le (fun j ↦ (hQ j).1) (fun j ↦ (hQ j).2.trans (by linarith))
      hWp μ hH hLip (mul_nonneg hη.le hWp.le))
  let ν := base.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (u*W*t y)))
  have hEq := growingDensityPin_withDensity_exp_eq r q u W μ hH
  have htf (y : Fin n → ℝ) := growingDensityIncrementTilt_mem_Icc r hq.1 y
  have hBounds : ∀ᵐ y ∂base, 0 ≤ t y ∧ t y ≤ 3*q := .of_forall htf
  have hExp := integrable_growingDensityPinPartition_exp base hWp.le ht hBounds u
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hExp.hasFiniteIntegral
  have hν : ν A ≤ ENNReal.ofReal ((n:ℝ)*(2*Real.exp (-η*W))) * ν univ := by
    change (μ.withDensity _).withDensity _ A ≤ _ * (μ.withDensity _).withDensity _ univ
    rw [hEq, Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hA,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [smul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    simpa only [mul_assoc, mul_left_comm, neg_mul] using
      mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (W*u*q)))) hTail
  have hBad : ν.real A ≤ c/6*ν.real univ := by
    have hReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν univ)) hν
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hReal
    exact hReal.trans (mul_le_mul_of_nonneg_right hSize (by positivity))
  have hAvg := growingDensityPin_smallBadSet_average ν (ht.const_mul (1-u)) hc₁
    (fun y ↦ mul_nonneg (sub_nonneg.mpr hu.2.le) (htf y).1)
    (fun y ↦ (mul_le_of_le_one_left (htf y).1 (by linarith [hu.1])).trans
      ((htf y).2.trans (by linarith [hq.2]))) hBad
  have hInt (f : (Fin n → ℝ) → ℝ) :
      (∫ y, f y ∂ν) = ∫ y, Real.exp (u*W*t y)*f y ∂base := by
    have hm : Measurable (fun y ↦ (Real.exp (u*W*t y)).toNNReal) :=
      measurable_real_toNNReal.comp
        (Real.continuous_exp.measurable.comp (ht.const_mul (u*W)))
    change (∫ y, f y ∂base.withDensity (fun y ↦ ((Real.exp (u*W*t y)).toNNReal : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hm]
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _), smul_eq_mul]
  have hNorm : ν.real univ = growingDensityPinPartition base W t u := by
    simpa only [integral_const, smul_eq_mul, mul_one, growingDensityPinPartition] using
      (hInt (fun _ ↦ 1))
  rw [hInt, hNorm] at hAvg
  simpa only [mul_left_comm (Real.exp _), ← integral_const_mul, mul_comm (Real.exp _)] using hAvg

private theorem openPath_logPrefactor_le_of_coordinateBounds {n : ℕ} {L : ℝ}
    {H : (Fin n → ℝ) → ℝ}
    (hLip : ∀ i y a, H y-H (openPathCoordinateShift y i a) ≤ L*|a|) (y : Fin n → ℝ) :
    H y-H 0 ≤ L*∑ i, |y i| := by
  let coordinates (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then y i else 0
  have hBound (s : Finset (Fin n)) : H (coordinates s)-H 0 ≤ L*∑ i ∈ s, |y i| := by
    induction s using Finset.induction_on with
    | empty =>
      have h : coordinates ∅ = 0 := by funext i; simp [coordinates]
      simp [h]
    | @insert i s hi ih =>
      have hShift : openPathCoordinateShift (coordinates (insert i s)) i (-y i) = coordinates s := by
        funext j
        by_cases h : j = i
        · subst j
          simp [coordinates, hi]
        · rw [openPathCoordinateShift_off _ _ h]
          simp [coordinates, h]
      have h := hLip i (coordinates (insert i s)) (-y i)
      rw [hShift, abs_neg] at h
      rw [Finset.sum_insert hi, mul_add]
      linarith only [h, ih]
  simpa [coordinates, Finset.mem_univ] using hBound Finset.univ

/-- Uniform exponential tail for the rescaled missing direction in both
pin branches, using just the fixed-branch coordinate log-slope bound. -/
theorem exists_growingDensityPin_branch_direction_tail {δ L : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ q ∈ Icc 0 (1-δ), ∀ W : ℕ, W₀ ≤ (W:ℝ) → (n:ℝ)*(2*Real.exp (-η*W)) ≤ c/6 →
      ∀ H : (Fin n → ℝ) → ℝ, Measurable H →
      (∀ i y a, H y-H (openPathCoordinateShift y i a) ≤ L*|a|) →
      ∀ a b : ℕ, a+b=1 → ∀ x : ℝ,
        let base := volume.withDensity (openPathGibbsWeight (fun _ ↦ q) W H)
        let t := growingDensityIncrementTilt r q
        let Z := growingDensityPinPartition base W t
        let p := growingDensityPinnedBetaWeight a (W-2+b) (fun u ↦ Z u/Z 0)
        ((∫ u in Ioo (0:ℝ) 1 ∩ {u | x < (W:ℝ)*u}, p u) / (∫ u in Ioo (0:ℝ) 1, p u)) ≤
          2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(16/c)^(a+1)*Real.exp (-c*x/8) := by
  obtain ⟨d,c,η,W₁,hc,hc₁,hη,hW₁,hM⟩ := exists_growingDensityPin_partitionMargin hδ hδ' hL
  let W₀ := max W₁ (max (2*L+2) (8/c))
  refine ⟨d,c,η,W₀,hc,hη,hW₁.trans_le (le_max_left _ _),?_⟩
  intro n r hr q hq W hW hSize H hH hLip a b hab x base t Z p
  have hW₂ : 2*L+2 ≤ (W:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have hW₈ : 8/c ≤ (W:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hW
  have hWpos : 0 < (W:ℝ) := by linarith
  have hTwo : 2 ≤ W := by exact_mod_cast (show (2:ℝ) ≤ (W:ℝ) by linarith)
  have hWidth : 4 ≤ (c/2)*(W:ℝ) := by linarith [(div_le_iff₀ hc).mp hW₈]
  have : IsFiniteMeasure base := isFiniteMeasure_withDensity
    (openPathGibbsWeight_lintegral_ne_top (fun _ ↦ q) (fun _ ↦ hq.1)
      (fun _ ↦ hq.2.trans (by linarith)) hWpos.le (by linarith)
      (openPath_logPrefactor_le_of_coordinateBounds hLip))
  have : NeZero base := ⟨by
    intro hZero
    have hPos := openPathGibbsWeight_lintegral_pos (fun _ : Fin (n+1) ↦ q) W hH
    have hEq := withDensity_apply (μ := volume) (openPathGibbsWeight (fun _ ↦ q) W H) MeasurableSet.univ
    change base Set.univ = _ at hEq
    simp only [hZero, Measure.restrict_univ] at hEq
    exact hPos.ne' hEq.symm⟩
  have hMargin := hM r hr q hq W ((le_max_left _ _).trans hW) hSize volume H hH hLip
  have h := growingDensityPinPartition_branch_tail base hTwo hab (show 0 < c/2 by positivity)
    hWidth (mul_nonneg (by norm_num) hq.1) (measurable_growingDensityIncrementTilt r q)
    (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) hMargin x
  have hRatio : 8/(c/2) = 16/c := by field_simp; norm_num
  simpa only [hRatio, show -(c/2)*x/4 = -c*x/8 by ring] using h

end NHBandPoisson
