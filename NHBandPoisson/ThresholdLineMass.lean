module

public import NHBandPoisson.MassSplitLineIntegral

/-! The one-direction threshold estimate in Section 2 of BandColumn_expanded. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

/-- Weight the first mass by the event that the second reaches the threshold. -/
noncomputable def thresholdShare (u a b : ℝ) : ℝ := if u ≤ b then a else 0

theorem measurable_thresholdShare {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    (u : ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x ↦ thresholdShare u (a x) (b x) :=
  Measurable.ite (measurableSet_le measurable_const hb) ha measurable_const

/-- The change of variable is the log of the tilted group's share in the
two-group system. The threshold restricts its image to [log u, 0]. -/
theorem lintegral_threshold_tilt {A B C u : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hc : 0 < C) (hu : 0 < u) (D : ℝ → ℝ) (hd : ∀ t, C + B * Real.exp t ≤ D t) :
    (∫⁻ t : ℝ, ENNReal.ofReal (thresholdShare u (A / D t) (B * Real.exp t / D t))) ≤
      ENNReal.ofReal (Real.log (1 / u)) * ENNReal.ofReal (A / C) := by
  let s (t : ℝ) := B * Real.exp t
  have hs (t : ℝ) : 0 < s t := mul_pos hb (Real.exp_pos t)
  let f (t : ℝ) := Real.log (s t / (C + s t))
  have hder (t : ℝ) : HasDerivAt f (C / (C + s t)) t := by
    have he : HasDerivAt s (s t) t := (Real.hasDerivAt_exp t).const_mul B
    have hp := hs t
    have hcp := add_pos hc hp
    convert (he.div (he.const_add C) hcp.ne').log (div_pos hp hcp).ne' using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  have hinj : Function.Injective f := by
    intro x y h
    have hxy := congrArg Real.exp h
    simp only [f, Real.exp_log (div_pos (hs _) (add_pos hc (hs _)))] at hxy
    have he := (div_eq_div_iff (add_pos hc (hs x)).ne' (add_pos hc (hs y)).ne').mp hxy
    have he' : s x = s y := mul_left_cancel₀ hc.ne' (by nlinarith only [he] : C * s x = C * s y)
    exact Real.exp_injective (mul_left_cancel₀ hb.ne' he')
  let S := f ⁻¹' Icc (Real.log u) 0
  have hm : MeasurableSet S :=
    (isClosed_Icc.preimage (show Continuous f from continuous_iff_continuousAt.mpr
      fun t ↦ (hder t).continuousAt)).measurableSet
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul hm
    (fun t _ ↦ (hder t).hasDerivWithinAt) hinj.injOn (fun _ ↦ ENNReal.ofReal (A / C))
  calc
    _ ≤ ∫⁻ t : ℝ, S.indicator (fun y ↦ ENNReal.ofReal |C / (C + s y)| *
        ENNReal.ofReal (A / C)) t := by
      apply lintegral_mono
      intro t
      have hp := hs t
      have hcp := add_pos hc hp
      change ENNReal.ofReal (thresholdShare u (A / D t) (s t / D t)) ≤ _
      unfold thresholdShare
      split_ifs with he
      · have ht : t ∈ S := by
          change Real.log (s t / (C + s t)) ∈ Icc (Real.log u) 0
          exact ⟨Real.log_le_log hu (he.trans (div_le_div_of_nonneg_left hp.le hcp (hd t))),
            Real.log_nonpos (div_pos hp hcp).le ((div_le_one hcp).mpr (by linarith))⟩
        rw [indicator_of_mem ht, abs_of_pos (div_pos hc hcp),
          ← ENNReal.ofReal_mul (div_pos hc hcp).le,
          show C / (C + s t) * (A / C) = A / (C + s t) by field_simp]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left ha hcp (hd t))
      · simp
    _ = ∫⁻ _ in f '' S, ENNReal.ofReal (A / C) := by rw [lintegral_indicator hm, hj]
    _ ≤ ∫⁻ _ in Icc (Real.log u) 0, ENNReal.ofReal (A / C) :=
      lintegral_mono_set (image_preimage_subset _ _)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, zero_sub, one_div, Real.log_inv, mul_comm]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Deterministic line integral for the unaveraged form of (2.15). -/
theorem lintegral_lineMassShare_threshold_le {u : ℝ} (hu : 0 < u) (m h : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hTot : 0 < ∑ i, m i) (A B H : Finset I) (hA : A ⊆ H) (hB : B ⊆ H)
    (hAB : Disjoint A B) (h₀ : ∀ i ∈ A, h i = 0) (h₁ : ∀ i ∈ B, h i = 1)
    (hC : ∀ i ∈ Hᶜ, h i = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal (thresholdShare u (lineMassShare m h t A) (lineMassShare m h t B))) ≤
      ENNReal.ofReal (Real.log (1 / u)) * ENNReal.ofReal (lineMassShare m h 0 H) := by
  let a := ∑ i ∈ A, m i
  let b := ∑ i ∈ B, m i
  let c := ∑ i ∈ Hᶜ, m i
  let η := ∑ i ∈ H, m i
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ hm i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ hm i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ hm i
  have hη : 0 ≤ η := Finset.sum_nonneg fun i _ ↦ hm i
  have hA' (t : ℝ) : (∑ i ∈ A, lineMass m h t i) = a := by
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, h₀ i hi]
  have hB' (t : ℝ) : (∑ i ∈ B, lineMass m h t i) = b * Real.exp t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, h₁ i hi]
  have hC' (t : ℝ) : (∑ i ∈ Hᶜ, lineMass m h t i) = c := by
    exact Finset.sum_congr rfl fun i hi ↦ by simp [lineMass, hC i hi]
  by_cases hza : a = 0
  · simp [thresholdShare, lineMassShare, hA', hza]
  by_cases hzb : b = 0
  · simp [thresholdShare, lineMassShare, hB', hzb, not_le.mpr hu]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hza)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hzb)
  have hac : 0 < a + c := add_pos_of_pos_of_nonneg hap hc
  have hsum : η + c = ∑ i, m i := Finset.sum_add_sum_compl H m
  have hmass : a ≤ η := Finset.sum_le_sum_of_subset_of_nonneg hA (fun i _ _ ↦ hm i)
  have hpart (t : ℝ) : a + c + b * Real.exp t ≤ ∑ i, lineMass m h t i := by
    have hd : Disjoint (A ∪ B) Hᶜ :=
      Finset.disjoint_left.mpr (fun i hi hj ↦ (Finset.mem_compl.mp hj)
        ((Finset.mem_union.mp hi).elim (fun hi ↦ hA hi) (fun hi ↦ hB hi)))
    calc
      _ = ∑ i ∈ (A ∪ B) ∪ Hᶜ, lineMass m h t i := by
        rw [Finset.sum_union hd, Finset.sum_union hAB, hA', hB', hC']
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        lineMass_nonneg m h hm t i
  rw [lineMassShare_zero]
  simp only [lineMassShare, hA', hB']
  refine (lintegral_threshold_tilt ha hbp hac hu _ hpart).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply ENNReal.ofReal_le_ofReal
  rw [← hsum]
  apply (div_le_div_iff₀ hac (hsum ▸ hTot)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hmass) hc]

end NHBandPoisson
