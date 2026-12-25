module

public import NHBandPoisson.PoissonNearestAtomAt

/-! Two different centers have a nontrivial probability of sharing
their nearest atom. Disjoint Poisson count events give explicit bounds. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem volumeReal_complex_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball a r) = Real.pi * r^2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

theorem nearestAtomAt_eq_probability_lower (a b : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.pi * r^2 * Real.exp (-(Real.pi * (dist a b + r)^2)) ≤
      law.real {p | nearestAtomAt a p = nearestAtomAt b p} := by
  let E := ball a r
  let D := ball b (dist a b + r)
  let F := D \ E
  have hSub : E ⊆ D := by
    intro w hw
    exact mem_ball.mpr ((dist_triangle w a b).trans_lt (by linarith [mem_ball.mp hw]))
  have hDis : Disjoint E F := disjoint_sdiff_right
  have hUnion : E ∪ F = D := by
    ext w
    constructor
    · exact fun h ↦ h.elim (fun hW ↦ hSub hW) And.left
    · intro h
      by_cases hE : w ∈ E
      · exact Or.inl hE
      · exact Or.inr ⟨h, hE⟩
  have hE : MeasurableSet E := measurableSet_ball
  have hD : MeasurableSet D := measurableSet_ball
  have hF : MeasurableSet F := hD.diff hE
  have hEb : Bornology.IsBounded E := isBounded_ball
  have hDb : Bornology.IsBounded D := isBounded_ball
  have hFb : Bornology.IsBounded F := hDb.subset sdiff_subset
  let P := {p : State | borelWindowCount E p = 1 ∧ borelWindowCount F p = 0}
  have hP : law.real P = volume.real E * Real.exp (-volume.real D) := by
    change law.real {p | borelWindowCount E p ∈ ({1} : Set ℕ) ∧
      borelWindowCount F p ∈ ({0} : Set ℕ)} = _
    rw [real_borelWindowCount_pair_of_disjoint hE hF hEb hFb hDis,
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    have hArea : volume.real E + volume.real F = volume.real D := by
      rw [← measureReal_union hDis hF
        (measure_lt_top_of_subset subset_closure (hEb.isCompact_closure.measure_lt_top (μ := volume)).ne).ne
        (measure_lt_top_of_subset subset_closure (hFb.isCompact_closure.measure_lt_top (μ := volume)).ne).ne, hUnion]
    simp only [pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      show ((volume E).toNNReal : ℝ) = volume.real E from rfl,
      show ((volume F).toNNReal : ℝ) = volume.real F from rfl]
    rw [← hArea, neg_add, Real.exp_add]
    ring
  have hImp : ∀ᵐ p ∂law, p ∈ P → nearestAtomAt a p = nearestAtomAt b p := by
    filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, ae_translatedRadialSpectralPoint_order_and_atoms a,
      ae_translatedRadialSpectralPoint_order_and_atoms b] with p hAtoms ha hb hp
    have hCount : borelWindowCount D p = 1 := by
      rw [← hUnion, borelWindowCount_union_of_disjoint hE hF hEb hFb hDis, hp.1, hp.2, add_zero]
    exact nearestAtomAt_eq_of_shared_count_one hAtoms hD hDb hCount
      (hSub (nearestAtomAt_mem_ball_of_count_pos a p ha.1 ha.2 (by rw [← show E = ball a r from rfl, hp.1]; decide)))
      (nearestAtomAt_mem_ball_of_count_pos b p hb.1 hb.2 (by rw [← show D = ball b (dist a b + r) from rfl, hCount]; decide))
  have hProb := ENNReal.toReal_mono (measure_ne_top law {p | nearestAtomAt a p = nearestAtomAt b p})
    (measure_mono_ae hImp)
  change law.real P ≤ _ at hProb
  rw [hP, volumeReal_complex_ball a hr.le, volumeReal_complex_ball b (by linarith [dist_nonneg (x := a) (y := b)])] at hProb
  exact hProb

theorem nearestAtomAt_eq_probability_upper (a b : ℂ) (hab : a ≠ b) :
    law.real {p | nearestAtomAt a p = nearestAtomAt b p} ≤
      1 - (1 - Real.exp (-(Real.pi * (dist a b / 3)^2)))^2 := by
  let r := dist a b / 3
  have hr : 0 < r := div_pos (dist_pos.mpr hab) (by norm_num)
  let E := ball a r
  let F := ball b r
  have hE : MeasurableSet E := measurableSet_ball
  have hF : MeasurableSet F := measurableSet_ball
  have hDis : Disjoint E F := by
    rw [Set.disjoint_left]
    intro w hw hw'
    have h := dist_triangle a w b
    have ha : dist a w < r := dist_comm w a ▸ mem_ball.mp hw
    have hb : dist w b < r := mem_ball.mp hw'
    unfold r at ha hb
    linarith only [h, ha, hb, dist_pos.mpr hab]
  let P := {p : State | borelWindowCount E p ∈ ({0} : Set ℕ)ᶜ ∧ borelWindowCount F p ∈ ({0} : Set ℕ)ᶜ}
  let S := {p : State | nearestAtomAt a p = nearestAtomAt b p}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)
  have hP : law.real P = (1 - Real.exp (-(Real.pi * r^2)))^2 := by
    unfold P
    rw [real_borelWindowCount_pair_of_disjoint hE hF isBounded_ball isBounded_ball hDis]
    simp only [measureReal_compl (measurableSet_singleton _), probReal_univ,
      poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      show ((volume E).toNNReal : ℝ) = volume.real (ball a r) from rfl,
      show ((volume F).toNNReal : ℝ) = volume.real (ball b r) from rfl]
    rw [volumeReal_complex_ball a hr.le, volumeReal_complex_ball b hr.le]
    exact (pow_two _).symm
  have hImp : ∀ᵐ p ∂law, p ∈ P → p ∈ Sᶜ := by
    filter_upwards [ae_translatedRadialSpectralPoint_order_and_atoms a,
      ae_translatedRadialSpectralPoint_order_and_atoms b] with p ha hb hp
    have hA := nearestAtomAt_mem_ball_of_count_pos a p ha.1 ha.2 (R := r)
      (Nat.pos_of_ne_zero (fun he ↦ hp.1 (mem_singleton_iff.mpr he)))
    have hB := nearestAtomAt_mem_ball_of_count_pos b p hb.1 hb.2 (R := r)
      (Nat.pos_of_ne_zero (fun he ↦ hp.2 (mem_singleton_iff.mpr he)))
    intro he
    exact Set.disjoint_left.mp hDis hA ((show nearestAtomAt a p = nearestAtomAt b p from he) ▸ hB)
  have hProb := ENNReal.toReal_mono (measure_ne_top law Sᶜ) (measure_mono_ae hImp)
  change law.real P ≤ law.real Sᶜ at hProb
  rw [hP, measureReal_compl hS, probReal_univ] at hProb
  change law.real S ≤ 1 - (1 - Real.exp (-(Real.pi * r^2)))^2
  linarith only [hProb]

end NHBandPoisson.PlanarPoissonSample
