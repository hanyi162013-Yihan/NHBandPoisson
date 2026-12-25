module

public import NHBandPoisson.PoissonClippedSwitchBlockCoupling
public import NHBandPoisson.PoissonSwitchVarianceRealLength
public import NHBandPoisson.SeparatedUnitBlocks
public import NHBandPoisson.SquareMomentComparison

/-! Over a long observation interval, the discarded buffer windows
contribute only their cardinality to the variance of the error. The
remaining error comes from disk localization and clipping. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

def clippedPoissonSwitchBlock {J : Type*} [Fintype J] (a : J → ℝ) (R : ℝ) (K : ℕ)
    (q : FinitePlanarPoisson.State) : ℝ :=
  ∑ j, clippedFiniteRestrictedUnitSwitchCount (a j) R K q

theorem measurable_clippedPoissonSwitchBlock {J : Type*} [Fintype J] (a : J → ℝ) (R : ℝ) (K : ℕ) :
    Measurable (clippedPoissonSwitchBlock a R K) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_clippedFiniteRestrictedUnitSwitchCount (a j) R K

theorem clippedPoissonSwitchBlock_mem_Icc {J : Type*} [Fintype J] (a : J → ℝ) (R : ℝ) (K : ℕ)
    (q : FinitePlanarPoisson.State) :
    clippedPoissonSwitchBlock a R K q ∈ Icc 0 ((Fintype.card J:ℝ)*K) := by
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ ?_),?_⟩
  · unfold clippedFiniteRestrictedUnitSwitchCount
    positivity
  · calc
      _ ≤ ∑ _ : J, (K:ℝ) := Finset.sum_le_sum (fun _ _ ↦ min_le_left _ _)
      _ = _ := by simp

set_option maxHeartbeats 6000000 in
theorem exists_poissonSeparatedBlockApproximation :
    ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ (m b g K : ℕ) {R : ℝ} (_hR : 0 ≤ R) (_hG : 2*(R+2) ≤ (g:ℝ)+1),
      let a (i : Fin m) (j : Fin b) := (separatedUnitBlockIndex g i j:ℝ)
      let ν := Measure.pi (fun i ↦ stateLaw (volume.restrict (poissonUnitBlockDisk (a i) R)))
      ∃ P : Measure (State × (Fin m → FinitePlanarPoisson.State)),
        P.map Prod.fst = law ∧ P.map Prod.snd = ν ∧
          Var[fun p ↦ poissonLineSwitchCountReal ((m*(b+g):ℕ):ℝ) p.1 -
            ∑ i, clippedPoissonSwitchBlock (a i) R K (p.2 i);P] ≤
            2*D*(m:ℝ)*g + 2*((m:ℝ)*b)^2 *
              (C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2))) := by
  obtain ⟨C,hC,hCouple⟩ := exists_poissonClippedSwitchBlocksCoupling
  obtain ⟨D,hD,hOmit⟩ := exists_poissonUnitSwitchFinsetVariance_le
  refine ⟨C,hC,D,hD,?_⟩
  intro m b g K R hR hG a ν
  have hSep : ∀ i i', i ≠ i' → ∀ j j', 2*(R+2) ≤ dist (a i j) (a i' j') :=
    fun _ _ hi j j' ↦ hG.trans (dist_separatedUnitBlockIndex_ge g hi j j')
  obtain ⟨P,hP,hQ,hCoupled⟩ := hCouple a hR hSep K
  let π : MeasurePreserving Prod.fst P law := ⟨measurable_fst,hP⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP ▸ inferInstance)
  refine ⟨P,hP,hQ,?_⟩
  let L := C*Real.exp (-(K:ℝ)/64)+(K:ℝ)^2*Real.exp (-(Real.pi*R^2))
  let S := separatedUnitBlockIndices m b g
  let T := Finset.range (m*(b+g)) \ S
  let U (j : ℕ) (p : State) : ℝ := poissonUnitSwitchCount (j:ℝ) p
  let E (i : Fin m × Fin b) (p : State × (Fin m → FinitePlanarPoisson.State)) :=
    (poissonUnitSwitchCount (a i.1 i.2) p.1:ℝ) -
      clippedFiniteRestrictedUnitSwitchCount (a i.1 i.2) R K (p.2 i.1)
  let F (p : State × (Fin m → FinitePlanarPoisson.State)) := ∑ i, E i p
  let O (p : State) := ∑ j ∈ T, U j p
  have hE (i : Fin m × Fin b) : MemLp (E i) 2 P := by
    let Y (p : State × (Fin m → FinitePlanarPoisson.State)) :=
      clippedFiniteRestrictedUnitSwitchCount (a i.1 i.2) R K (p.2 i.1)
    have hY : Measurable Y := (measurable_clippedFiniteRestrictedUnitSwitchCount _ _ _).comp
      ((measurable_pi_apply _).comp measurable_snd)
    have hYL : MemLp Y 2 P := (memLp_const (K:ℝ)).mono' hY.aestronglyMeasurable (ae_of_all _ (fun p ↦ by
      dsimp [Y,clippedFiniteRestrictedUnitSwitchCount]
      rw [abs_of_nonneg (by positivity)]
      exact min_le_left _ _))
    exact ((memLp_real_poissonUnitSwitchCount (a i.1 i.2)).comp_measurePreserving π).sub hYL
  have hFL : MemLp F 2 P := by
    convert memLp_finsetSum' (Finset.univ : Finset (Fin m × Fin b)) (fun i _ ↦ hE i) using 1
    funext p
    simp only [F,Finset.sum_apply]
  have hOM : Measurable O := Finset.measurable_fun_sum _ (fun j _ ↦ measurable_real_poissonUnitSwitchCount _)
  have hOL : MemLp (O ∘ Prod.fst) 2 P := by
    apply MemLp.comp_measurePreserving _ π
    convert memLp_finsetSum' T (fun j _ ↦ memLp_real_poissonUnitSwitchCount (j:ℝ)) using 1
    funext p
    simp only [O,U,Finset.sum_apply]
  have hVarF : Var[F;P] ≤ ((m:ℝ)*b)^2*L := by
    rw [variance_eq_sub hFL]
    have hI := integral_finsetSum_sq_le (μ:=P) (Finset.univ : Finset (Fin m × Fin b)) (fun i _ ↦ hE i)
    calc
      _ ≤ ∫ p, (F p)^2 ∂P := sub_le_self _ (sq_nonneg _)
      _ ≤ ((m:ℝ)*b)*∑ i : Fin m × Fin b, ∫ p, (E i p)^2 ∂P := by
        simpa only [F,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hI
      _ ≤ ((m:ℝ)*b)*∑ _ : Fin m × Fin b, L := by
        gcongr with i hi
        exact hCoupled i.1 i.2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul]; ring
  have hVarO : Var[O ∘ Prod.fst;P] ≤ (m:ℝ)*g*D := by
    rw [← variance_map (hOM.aemeasurable) π.measurable.aemeasurable,hP]
    have h := hOmit T
    change Var[O;law] ≤ (T.card:ℝ)*D at h
    rw [show T.card = m*g from card_separatedUnitBlockIndices_compl m b g,Nat.cast_mul] at h
    exact h
  have hEq : (fun p ↦ poissonLineSwitchCountReal ((m*(b+g):ℕ):ℝ) p.1 -
      ∑ i, clippedPoissonSwitchBlock (a i) R K (p.2 i)) =ᵐ[P] (O ∘ Prod.fst)+F := by
    have h := π.quasiMeasurePreserving.ae (ae_poissonLineSwitchCountReal_eq_unitSum (m*(b+g)))
    filter_upwards [h] with p hp
    change poissonLineSwitchCountReal ((m*(b+g):ℕ):ℝ) p.1 = poissonUnitSwitchSum (m*(b+g)) p.1 at hp
    change poissonLineSwitchCountReal ((m*(b+g):ℕ):ℝ) p.1 - _ = O p.1+F p
    rw [hp]
    have hTotal : poissonUnitSwitchSum (m*(b+g)) p.1 =
        O p.1+∑ i : Fin m, ∑ j : Fin b, (poissonUnitSwitchCount (a i j) p.1:ℝ) := by
      change (∑ j ∈ Finset.range (m*(b+g)), U j p.1) = _
      rw [← Finset.sum_sdiff (f:=fun j ↦ U j p.1) (separatedUnitBlockIndices_subset m b g)]
      change (∑ j ∈ T, U j p.1)+(∑ j ∈ S,U j p.1) = _
      rw [sum_separatedUnitBlockIndices]
    rw [hTotal]
    simp only [F,Fintype.sum_prod_type,E,clippedPoissonSwitchBlock,Finset.sum_sub_distrib]
    ring
  rw [variance_congr hEq,variance_add hOL hFL]
  have hCov := abs_covariance_le_scaled_variance hOL hFL (c:=1) zero_lt_one
  simp only [one_mul,div_one] at hCov
  have hCov' := le_abs_self (cov[O ∘ Prod.fst,F;P])
  change _ ≤ 2*D*(m:ℝ)*g+2*((m:ℝ)*b)^2*L
  nlinarith only [hVarF,hVarO,hCov,hCov']

end NHBandPoisson.PlanarPoissonSample
