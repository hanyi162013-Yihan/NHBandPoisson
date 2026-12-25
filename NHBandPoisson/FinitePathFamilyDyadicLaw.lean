module

public import NHBandPoisson.FiniteBrownianBranchMarginals
public import NHBandPoisson.UnitDyadicInterpolationLinearMap
public import NHBandPoisson.WeakObservationLawStability
public import NHBandPoisson.GaussianMarkedCoordinateLimit

/-! Marginal tightness gives tightness of finitely many paths. Their
positive dyadic evaluations determine the joint law of paths starting
at zero, including a mark that is retained by the evaluations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem isTightMeasureSet_range_of_finite_marginals_tendsto
    {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MetricSpace (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    [∀ j, SecondCountableTopology (X j)] [∀ j, CompleteSpace (X j)]
    (P : ℕ → ProbabilityMeasure (∀ j, X j)) (Q : ∀ j, ProbabilityMeasure (X j))
    (h : ∀ j, Tendsto (fun n ↦ (P n).map (Function.eval j)) atTop (𝓝 (Q j))) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (∀ j, X j)) : Measure (∀ j, X j)) | μ ∈ range P} := by
  have hT (j : J) := isTightMeasureSet_of_isCompact_closure
    ((h j).isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) (h j).isCompact_insert_range.isClosed))
  simp_rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT ⊢
  intro ε hε
  let M : ℝ≥0∞ := (Fintype.card J:ℕ)+1
  let d := ε/M
  have hM : M ≠ ∞ := by dsimp [M]; finiteness
  have hd : 0 < d := ENNReal.div_pos_iff.mpr ⟨hε.ne',hM⟩
  choose K hK hMeasure using fun j ↦ hT j d hd
  refine ⟨Set.univ.pi K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  let μ := (P n : Measure (∀ j, X j))
  have hSub : (Set.univ.pi K)ᶜ ⊆ ⋃ j, (Function.eval j) ⁻¹' (K j)ᶜ := by
    intro p hp
    simp only [Set.mem_compl_iff,Set.mem_univ_pi] at hp
    obtain ⟨j,hj⟩ := not_forall.mp hp
    exact mem_iUnion.mpr ⟨j,hj⟩
  have hm (j : J) : μ ((Function.eval j) ⁻¹' (K j)ᶜ) ≤ d := by
    rw [← Measure.map_apply (measurable_pi_apply j) (hK j).measurableSet.compl]
    exact hMeasure j _ ⟨(P n).map (Function.eval j),mem_range_self n,rfl⟩
  calc
    _ ≤ μ (⋃ j, (Function.eval j) ⁻¹' (K j)ᶜ) := measure_mono hSub
    _ ≤ ∑' j, μ ((Function.eval j) ⁻¹' (K j)ᶜ) := measure_iUnion_le _
    _ ≤ (Fintype.card J:ℝ≥0∞)*d := by
      have hs : (∑ j, μ ((Function.eval j) ⁻¹' (K j)ᶜ)) ≤ ∑ _ : J, d :=
        Finset.sum_le_sum fun j _ ↦ hm j
      simpa only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hs
    _ ≤ M*d := mul_le_mul_of_nonneg_right (show (Fintype.card J:ℝ≥0∞) ≤ M from le_self_add) (zero_le)
    _ ≤ ε := ENNReal.mul_div_le

theorem ae_path_zero_of_map_eq_brownian
    {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) (D : X → Path)
    (hD : Measurable D) (h : P.map D = criticalRingLocalBrownianLaw) :
    ∀ᵐ p ∂(P : Measure X), D p 0 = 0 := by
  let S : Set Path := {f | f 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (continuous_eval_const (0:unitInterval)).measurable measurable_const
  have hM := congrArg ProbabilityMeasure.toMeasure h
  change (P : Measure X).map D = (criticalRingLocalBrownianLaw : Measure Path) at hM
  change ∀ᵐ p ∂(P : Measure X), D p ∈ S
  apply (ae_map_iff (f := D) hD.aemeasurable hS).mp
  rw [hM]
  exact ae_criticalRingLocalBrownianLaw_at_zero

set_option maxHeartbeats 10500000 in
theorem eq_of_marked_positive_dyadic_family_evals
    {X J : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype J]
    (P Q : ProbabilityMeasure (X × (J → Path)))
    (hP : ∀ᵐ p ∂(P : Measure (X × (J → Path))), ∀ j, p.2 j 0 = 0)
    (hQ : ∀ᵐ p ∂(Q : Measure (X × (J → Path))), ∀ j, p.2 j 0 = 0)
    (h : ∀ d : ℕ,
      let t := fun a : J × Fin (2^d) ↦ unitDyadicGrid d a.2.succ
      let E := ringFamilyEuclideanEval Prod.fst t
      P.map (Prod.map id E) = Q.map (Prod.map id E)) :
    P = Q := by
  let I (d : ℕ) := J × Fin (2^d)
  let E (d : ℕ) := ringFamilyEuclideanEval (Prod.fst : I d → J)
    (fun a ↦ unitDyadicGrid d a.2.succ)
  let K (d : ℕ) (v : EuclideanSpace ℝ (I d)) (j : J) :=
    unitDyadicGridInterpolateCLM d (Fin.cases 0 (fun i ↦ v (j,i)))
  have hK (d : ℕ) : Measurable (K d) := by
    apply Measurable.of_eval
    intro j
    apply (unitDyadicGridInterpolateCLM d).continuous.measurable.comp
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · exact measurable_const
    · exact (PiLp.continuous_apply 2 (fun _ : I d ↦ ℝ) (j,a)).measurable
  let G (d : ℕ) := Prod.map id (K d ∘ E d) (α₁ := X)
  have hG (d : ℕ) : Measurable (G d) := measurable_id.prodMap ((hK d).comp (E d).continuous.measurable)
  have hMap (d : ℕ) : P.map (G d) = Q.map (G d) := by
    have hm := congrArg (fun R : ProbabilityMeasure (X × EuclideanSpace ℝ (I d)) ↦
      (R : Measure (X × EuclideanSpace ℝ (I d))).map (Prod.map id (K d))) (h d)
    have h₁ : Measurable (Prod.map id (E d) (α₁ := X)) := measurable_id.prodMap (E d).continuous.measurable
    have h₂ : Measurable (Prod.map id (K d) (α₁ := X)) := measurable_id.prodMap (hK d)
    change (((P : Measure (X × (J → Path))).map (Prod.map id (E d))).map (Prod.map id (K d))) =
      (((Q : Measure (X × (J → Path))).map (Prod.map id (E d))).map (Prod.map id (K d))) at hm
    rw [Measure.map_map h₂ h₁,Measure.map_map h₂ h₁] at hm
    exact ProbabilityMeasure.toMeasure_injective hm
  have hLimit (p : X × (J → Path)) (hp : ∀ j, p.2 j 0 = 0) :
      Tendsto (fun d ↦ G d p) atTop (𝓝 p) := by
    refine tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j ↦ ?_)
    refine (tendsto_unitDyadicGridInterpolateCLM_eval (p.2 j)).congr fun d ↦ ?_
    change unitDyadicGridInterpolateCLM d (unitDyadicPathEvalCLM d (p.2 j)) =
      unitDyadicGridInterpolateCLM d (Fin.cases 0 (fun i ↦ E d p.2 (j,i)))
    congr 1
    funext i
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · change p.2 j (unitDyadicGrid d 0) = 0
      simpa only [unitDyadicGrid_zero] using hp j
    · rfl
  have hWeak (R : ProbabilityMeasure (X × (J → Path)))
      (hR : ∀ᵐ p ∂(R : Measure (X × (J → Path))), ∀ j, p.2 j 0 = 0) :
      Tendsto (fun d ↦ R.map (G d)) atTop (𝓝 R) := by
    have hT := tendsto_observationLaw_of_ae_tendsto (R : Measure (X × (J → Path))) hG
      measurable_id (hR.mono hLimit)
    change Tendsto (fun d ↦ R.map (G d)) atTop
      (𝓝 (observationLaw (R : Measure (X × (J → Path))) measurable_id)) at hT
    rwa [show observationLaw (R : Measure (X × (J → Path))) measurable_id = R from
      ProbabilityMeasure.toMeasure_injective Measure.map_id] at hT
  exact tendsto_nhds_unique ((hWeak P hP).congr hMap) (hWeak Q hQ)

set_option maxHeartbeats 6800000 in
theorem eq_of_positive_dyadic_family_evals {J : Type*} [Fintype J]
    (P Q : ProbabilityMeasure (J → Path))
    (hP : ∀ᵐ p ∂(P : Measure (J → Path)), ∀ j, p j 0 = 0)
    (hQ : ∀ᵐ p ∂(Q : Measure (J → Path)), ∀ j, p j 0 = 0)
    (h : ∀ d : ℕ,
      let t := fun a : J × Fin (2^d) ↦ unitDyadicGrid d a.2.succ
      let E := ringFamilyEuclideanEval Prod.fst t
      P.map E = Q.map E) :
    P = Q := by
  let F (p : J → Path) : Unit × (J → Path) := ((),p)
  have hF : Measurable F := measurable_const.prodMk measurable_id
  have hZero (R : ProbabilityMeasure (J → Path))
      (hR : ∀ᵐ p ∂(R : Measure (J → Path)), ∀ j, p j 0 = 0) :
      ∀ᵐ p ∂(R.map F : Measure (Unit × (J → Path))), ∀ j, p.2 j 0 = 0 := by
    let S : Set (Unit × (J → Path)) := {p | ∀ j, p.2 j 0 = 0}
    have hS : MeasurableSet S := by
      have he : S = ⋂ j : J, {p : Unit × (J → Path) | p.2 j 0 = 0} := by ext; simp [S]
      rw [he]
      exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
        ((continuous_eval_const (0:unitInterval)).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd)) measurable_const
    change ∀ᵐ p ∂(R : Measure (J → Path)).map F, p ∈ S
    exact (ae_map_iff (f := F) hF.aemeasurable hS).mpr hR
  have hEq := eq_of_marked_positive_dyadic_family_evals (P.map F) (Q.map F) (hZero P hP) (hZero Q hQ) (by
    intro d t E
    let G (x : EuclideanSpace ℝ (J × Fin (2^d))) := ((),x)
    have hG : Measurable G := measurable_const.prodMk measurable_id
    have hE := E.continuous.measurable
    have he := congrArg (fun R : ProbabilityMeasure (EuclideanSpace ℝ (J × Fin (2^d))) ↦
      (R : Measure (EuclideanSpace ℝ (J × Fin (2^d)))).map G) (h d)
    apply ProbabilityMeasure.toMeasure_injective
    change (((P : Measure (J → Path)).map F).map (Prod.map id E)) =
      (((Q : Measure (J → Path)).map F).map (Prod.map id E))
    change (((P : Measure (J → Path)).map E).map G) =
      (((Q : Measure (J → Path)).map E).map G) at he
    rw [Measure.map_map hG hE,Measure.map_map hG hE] at he
    have hMap : Measurable (Prod.map id E (α₁ := Unit)) := measurable_id.prodMap hE
    rw [Measure.map_map hMap hF,Measure.map_map hMap hF]
    exact he)
  have he := congrArg (fun R : ProbabilityMeasure (Unit × (J → Path)) ↦
    (R : Measure (Unit × (J → Path))).map Prod.snd) hEq
  change (((P : Measure (J → Path)).map F).map Prod.snd) =
    (((Q : Measure (J → Path)).map F).map Prod.snd) at he
  rw [Measure.map_map measurable_snd hF,Measure.map_map measurable_snd hF,
    show Prod.snd ∘ F = id from rfl,Measure.map_id,Measure.map_id] at he
  exact ProbabilityMeasure.toMeasure_injective he

end NHBandPoisson
