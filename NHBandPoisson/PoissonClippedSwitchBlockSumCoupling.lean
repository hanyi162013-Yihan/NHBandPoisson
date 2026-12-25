module

public import NHBandPoisson.PoissonSeparatedBlockApproximation

/-! The error bound from the clipped coupling also controls each
block sum, with a separate cardinality for every block. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

set_option maxHeartbeats 4000000 in
theorem exists_poissonClippedSwitchBlockSumCoupling :
    ∃ C > (0:ℝ), ∀ {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
      (a : ∀ i, J i → ℝ) {R : ℝ} (_hR : 0 ≤ R)
      (_hSep : ∀ i j, i ≠ j → ∀ (k : J i) (l : J j), 2*(R+2) ≤ dist (a i k) (a j l)) (K : ℕ),
      ∃ P : Measure (State × (I → FinitePlanarPoisson.State)),
        P.map Prod.fst = law ∧
        P.map Prod.snd = Measure.pi (fun i ↦ stateLaw (volume.restrict (poissonUnitBlockDisk (a i) R))) ∧
        ∀ i, Var[fun p ↦ (∑ j, (poissonUnitSwitchCount (a i j) p.1:ℝ)) -
            clippedPoissonSwitchBlock (a i) R K (p.2 i);P] ≤
          (Fintype.card (J i):ℝ)^2 * (C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2))) := by
  obtain ⟨C,hC,h⟩ := exists_poissonClippedSwitchDependentBlocksCoupling
  refine ⟨C,hC,?_⟩
  intro I _ J _ a R hR hSep K
  obtain ⟨P,hP,hQ,hError⟩ := h (J:=J) a hR hSep K
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP ▸ inferInstance)
  refine ⟨P,hP,hQ,?_⟩
  intro i
  let F (j : J i) (p : State × (I → FinitePlanarPoisson.State)) :=
    (poissonUnitSwitchCount (a i j) p.1:ℝ)-clippedFiniteRestrictedUnitSwitchCount (a i j) R K (p.2 i)
  have hF (j : J i) : MemLp (F j) 2 P := by
    have hY : Measurable (fun p : State × (I → FinitePlanarPoisson.State) ↦
        clippedFiniteRestrictedUnitSwitchCount (a i j) R K (p.2 i)) :=
      (measurable_clippedFiniteRestrictedUnitSwitchCount _ _ _).comp
        ((measurable_pi_apply i).comp measurable_snd)
    apply ((memLp_real_poissonUnitSwitchCount (a i j)).comp_measurePreserving π).sub
    apply (memLp_const (K:ℝ)).mono' hY.aestronglyMeasurable
    apply ae_of_all
    intro p
    unfold clippedFiniteRestrictedUnitSwitchCount
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _
  let E (p : State × (I → FinitePlanarPoisson.State)) := ∑ j, F j p
  have hE : MemLp E 2 P := memLp_finsetSum _ (fun j _ ↦ hF j)
  let U := C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2))
  have he : (fun p : State × (I → FinitePlanarPoisson.State) ↦
        (∑ j, (poissonUnitSwitchCount (a i j) p.1:ℝ))-clippedPoissonSwitchBlock (a i) R K (p.2 i)) = E := by
    funext p
    simp only [E,F,Finset.sum_sub_distrib,clippedPoissonSwitchBlock]
  rw [he,variance_eq_sub hE]
  calc
    _ ≤ ∫ p, (E p)^2 ∂P := sub_le_self _ (sq_nonneg _)
    _ ≤ (Fintype.card (J i):ℝ)*∑ j, ∫ p, (F j p)^2 ∂P := by
      simpa only [E,Finset.card_univ] using
        integral_finsetSum_sq_le (Finset.univ : Finset (J i)) (fun j _ ↦ hF j)
    _ ≤ (Fintype.card (J i):ℝ)*∑ _ : J i, U := by
      gcongr with j _
      exact hError i j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,U]; ring

end NHBandPoisson.PlanarPoissonSample
