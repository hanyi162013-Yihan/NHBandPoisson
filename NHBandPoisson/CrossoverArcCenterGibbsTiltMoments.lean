module

public import NHBandPoisson.CrossoverRankOneScalarCorrection
public import NHBandPoisson.CrossoverPinnedScalarReferenceLaw
public import NHBandPoisson.QuadraticRingIncrementCubeTail
public import NHBandPoisson.PinnedRingGibbsQuadraticComparison

/-! The unnormalized Gibbs change of measure on the amplitude cube has
positive and negative exponential moments with constants uniform in width. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

theorem ringGibbsLogRatio_zero_eq_positiveCorrection {l : ℕ} (q W : ℝ) (y : RingIncrements (l+1)) :
    ringGibbsLogRatio q W (fun _ ↦ 0) y=crossoverRankOnePositiveScalarCorrection q W y.val := by
  unfold ringGibbsLogRatio crossoverRankOnePositiveScalarCorrection
  rw [Finset.sum_sub_distrib,sum_crossoverScalarFrameStepEnergy,sum_crossoverScalarActionQuadratic]
  ring

theorem exists_integral_cube_exp_crossoverArcCenterGibbsTilt_le {P : ℝ} (hP : 0<P) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ l : ℕ, 3≤l+1 → ∀ {W ρ : ℝ}, 0<W → 0<ρ → ρ≤r →
      ∀ t : ℝ, |t|≤P →
      let Q := (quadraticRingGaussianIncrementLaw 0 W l : Measure (RingIncrements (l+1)))
      let U := ringGibbsLogRatio (ℓ:=l+1) 0 W (fun _ ↦ 0)
      let F := (incrementCube (l+1) ρ).indicator (fun y ↦ Real.exp (t*U y))
      Integrable F Q ∧ (∫ y,F y ∂Q)≤Real.exp (C*((l+1:ℕ):ℝ)/W) := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverPinnedAffineClippedTilt_bounds (δ:=1) zero_lt_one le_rfl hP
    crossoverPositiveScalarRemainder crossoverPositiveScalarRemainder_affine
    (contDiffAt_crossoverPositiveScalarRemainder 0) (contDiffAt_crossoverPositiveScalarRemainder 1)
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num))
    (isBigO_crossoverPositiveScalarRemainder (by norm_num) (by norm_num))
  refine ⟨r,C,hr,hC,?_⟩
  intro l hl W ρ hW hρ hcut t ht Q U F
  let T (x : Fin (l+1)→ℝ) : RingIncrements (l+1) :=
    ⟨crossoverRankOneScalarReference 0 W x,sum_crossoverRankOneScalarReference 0 W x⟩
  let ν := crossoverGaussianBlockLaw (l+1)
  let V := crossoverPinnedAdjacentClippedSum (l:=l) (crossoverPositiveScalarRemainder 0) 0 W ρ
  have hT : Measurable T := (continuous_crossoverRankOneScalarReference 0 W).measurable.subtype_mk
  have hLaw : ν.map T=Q := map_crossoverPinnedScalarReference_eq_quadraticRingGaussianIncrementLaw
    (q:=0) (δ:=1) le_rfl zero_lt_one le_rfl (by norm_num) hW (by omega)
  have hcoef : |-(t*W)|≤P*W := by rw [abs_neg,abs_mul,abs_of_pos hW]; gcongr
  obtain ⟨hI,hB⟩ := H l hl (q:=0) le_rfl (by norm_num) hW hρ hcut (-(t*W)) hcoef
  have hm : Measurable F := (((measurable_ringGibbsLogRatio 0 W measurable_const).const_mul t).exp).indicator
    (measurableSet_incrementCube _ _)
  have hpt (x) : ‖F (T x)‖≤Real.exp (-(t*W)*V x) := by
    by_cases hx : T x∈incrementCube (l+1) ρ
    · unfold F
      rw [Set.indicator_of_mem hx,Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply le_of_eq; congr 1
      unfold U
      rw [ringGibbsLogRatio_zero_eq_positiveCorrection]
      change t*crossoverRankOnePositiveScalarCorrection 0 W (crossoverRankOneScalarReference 0 W x)=_
      rw [crossoverRankOnePositiveScalarCorrection_eq_clipped 0 W ρ x hx]
      unfold V
      ring
    · simpa [F,hx] using Real.exp_nonneg (-(t*W)*V x)
  have hi : Integrable (fun x ↦ F (T x)) ν := hI.mono' (hm.comp hT).aestronglyMeasurable (ae_of_all _ hpt)
  rw [← hLaw,integral_map hT.aemeasurable hm.aestronglyMeasurable]
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).mpr hi,?_⟩
  exact (integral_mono hi hI (fun x ↦ (le_abs_self _).trans (hpt x))).trans hB

end NHBandPoisson
