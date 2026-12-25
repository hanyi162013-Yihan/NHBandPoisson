module

public import NHBandPoisson.CrossoverConeRadialBridgeMesh
public import NHBandPoisson.UnitPathInteriorEvalLaw

/-! The analytic chamber bridge finite-dimensional laws admit a
unique continuous realization, given by the actual ordered log spectrum. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k
local notation "X[" k "]" => C(unitInterval,V[k]) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "L[" k "]" => C(unitInterval,V[k])

@[expose] def crossoverCholeskyConePositiveEval (k : ℕ) (p : X[k] × unitInterval) : P[k] :=
  ⟨crossoverCholeskyConeReadout k p.1 p.2,posDef_crossoverCholeskyConeReadout k p.1 p.2⟩

private theorem continuous_crossoverCholeskyConePositiveEval (k : ℕ) :
    Continuous (crossoverCholeskyConePositiveEval k) := by
  have hInd : Topology.IsInducing (Subtype.val : P[k] → M[k]) := .subtypeVal
  apply hInd.continuous_iff.mpr
  change Continuous (fun p : X[k] × unitInterval ↦ crossoverCholeskyConeReadout k p.1 p.2)
  exact continuous_eval.comp (((continuous_crossoverCholeskyConeReadout k).comp continuous_fst).prodMk continuous_snd)

theorem continuous_crossoverCholeskyConeSortedLogEval (k : ℕ) :
    Continuous (fun p : X[k] × unitInterval ↦
      crossoverConeSortedLogSpectrum (crossoverCholeskyConeReadout k p.1 p.2)) := by
  change Continuous ((fun A : P[k] ↦ crossoverConeSortedLogSpectrum A.val) ∘
    crossoverCholeskyConePositiveEval k)
  exact (continuous_crossoverConeSortedLogSpectrum k).comp (continuous_crossoverCholeskyConePositiveEval k)

@[expose] def crossoverCholeskyConeSortedLogPath (k : ℕ) (x : X[k]) : L[k] := by
  let e (t : unitInterval) : X[k] × unitInterval := (x,t)
  let Z (p : X[k] × unitInterval) := crossoverConeSortedLogSpectrum (crossoverCholeskyConeReadout k p.1 p.2)
  have he : Continuous e := continuous_const.prodMk continuous_id
  have hZ : Continuous Z := continuous_crossoverCholeskyConeSortedLogEval k
  exact ⟨Z ∘ e,hZ.comp he⟩

theorem continuous_crossoverCholeskyConeSortedLogPath (k : ℕ) :
    Continuous (crossoverCholeskyConeSortedLogPath k) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_crossoverCholeskyConeSortedLogEval k

@[expose] def crossoverPinnedWeylChamberBridgePathLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    ProbabilityMeasure L[k+1] :=
  let μ := crossoverWeightedCholeskyState hT k
  let F := crossoverCholeskyConeSortedLogPath (k+1)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverWeightedCholeskyState hT k
  ⟨μ.map F, (Measure.isProbabilityMeasure_map_iff
    (continuous_crossoverCholeskyConeSortedLogPath (k+1)).measurable.aemeasurable).mpr inferInstance⟩

theorem toMeasure_crossoverPinnedWeylChamberBridgePathLaw {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]) =
      (crossoverWeightedCholeskyState hT k).map (crossoverCholeskyConeSortedLogPath (k+1)) :=
  rfl

theorem ae_crossoverPinnedWeylChamberBridgePathLaw_loop {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ p ∂(crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]), p 0 = 0 ∧ p 1 = 0 := by
  let μ := crossoverWeightedCholeskyState hT k
  let F := crossoverCholeskyConeSortedLogPath (k+1)
  let G := crossoverCholeskyConeReadout (k+1)
  have hF := (continuous_crossoverCholeskyConeSortedLogPath (k+1)).measurable
  have hG := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hA : MeasurableSet {p : Q[k+1] | p 0 = 1 ∧ p 1 = 1} :=
    ((isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)).measurableSet
  have hB : MeasurableSet {p : L[k+1] | p 0 = 0 ∧ p 1 = 0} :=
    ((isClosed_eq (continuous_eval_const (0:unitInterval)) continuous_const).inter
      (isClosed_eq (continuous_eval_const (1:unitInterval)) continuous_const)).measurableSet
  have hLoop : ∀ᵐ x ∂μ, G x 0 = 1 ∧ G x 1 = 1 :=
    (ae_map_iff hG.aemeasurable hA).mp (ae_crossoverPinnedWeylConeBridgeLaw_loop hT k)
  rw [toMeasure_crossoverPinnedWeylChamberBridgePathLaw]
  apply (ae_map_iff hF.aemeasurable hB).mpr
  filter_upwards [hLoop] with x hx
  change crossoverConeSortedLogSpectrum (G x 0) = 0 ∧ crossoverConeSortedLogSpectrum (G x 1) = 0
  rw [hx.1,hx.2,crossoverConeSortedLogSpectrum_one]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2500000 in
theorem map_crossoverPinnedWeylChamberBridgePathLaw_mesh {T : ℝ} (hT : 0<T)
    (k n : ℕ) (t : Fin (n+1) → unitInterval) (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1)
    (ht : StrictMono t) :
    (crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]).map (fun p i ↦ p (t i)) =
      (crossoverConeWeylChamberBridgeMeshLaw hT k n t h₀ h₁ ht).map
        (fun y i ↦ (y i).val) := by
  let e (p : L[k+1]) (i : Fin (n+1)) := p (t i)
  let a (p : Q[k+1]) (i : Fin (n+1)) := crossoverConeSortedLogSpectrum (p (t i))
  let b (p : Q[k+1]) (i : Fin (n+1)) := crossoverConeChamberReadout (k+1) (p (t i))
  let j (y : Fin (n+1) → Y[k+1]) (i : Fin (n+1)) := (y i).val
  let F := crossoverCholeskyConeSortedLogPath (k+1)
  let G := crossoverCholeskyConeReadout (k+1)
  let μ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  have he : Measurable e := measurable_pi_iff.mpr fun i ↦ (continuous_eval_const (t i)).measurable
  have ha : Measurable a := measurable_pi_iff.mpr fun i ↦
    (measurable_crossoverConeSortedLogSpectrum (k+1)).comp (continuous_eval_const (t i)).measurable
  have hb : Measurable b := measurable_pi_iff.mpr fun i ↦
    (measurable_crossoverConeChamberReadout (k+1)).comp (continuous_eval_const (t i)).measurable
  have hj : Measurable j := measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hF := (continuous_crossoverCholeskyConeSortedLogPath (k+1)).measurable
  have hG := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have h : (crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]).map e = μ.map a := by
    unfold μ
    rw [toMeasure_crossoverPinnedWeylChamberBridgePathLaw,toMeasure_crossoverPinnedWeylConeBridgeLaw,
      Measure.map_map he hF,Measure.map_map ha hG]
    rfl
  have hAB : a =ᵐ[μ] j ∘ b := by
    filter_upwards [ae_crossoverPinnedWeylConeBridgeLaw_countableInterior_strictLogSpectrum hT k t h₀ h₁] with p hp
    funext i
    exact (crossoverConeChamberReadout_val (hp i).2).symm
  change (crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]).map e = _
  rw [h,Measure.map_congr hAB,← Measure.map_map hj hb,
    map_crossoverPinnedWeylConeBridgeLaw_radial_mesh hT k n t h₀ h₁ ht]

theorem eq_crossoverPinnedWeylChamberBridgePathLaw_of_mesh {T : ℝ} (hT : 0<T)
    (k : ℕ) (μ : ProbabilityMeasure L[k+1])
    (hμ : ∀ (n : ℕ) (t : Fin (n+1) → unitInterval) (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1)
      (ht : StrictMono t), (μ : Measure L[k+1]).map (fun p i ↦ p (t i)) =
        (crossoverConeWeylChamberBridgeMeshLaw hT k n t h₀ h₁ ht).map (fun y i ↦ (y i).val)) :
    μ = crossoverPinnedWeylChamberBridgePathLaw hT k := by
  apply probabilityMeasure_eq_of_ordered_interior_path_eval
  intro n t ht h₀ h₁
  have ht₀ (i : Fin (n+1)) : 0<t i := h₀.trans_le (ht.monotone (Fin.zero_le i))
  have ht₁ (i : Fin (n+1)) : t i<1 := (ht.monotone (Fin.le_last i)).trans_lt h₁
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [hμ n t ht₀ ht₁ ht,map_crossoverPinnedWeylChamberBridgePathLaw_mesh hT k n t ht₀ ht₁ ht]

theorem monotone_crossoverConeSortedLogSpectrum {k : ℕ} (A : M[k]) :
    Monotone (crossoverConeSortedLogSpectrum A) := by
  let s := (A.charpoly.roots.map (fun z ↦ Real.log z.re)).sort (· ≤ ·)
  have hCard : s.length = k := by
    unfold s
    rw [Multiset.length_sort,Multiset.card_map,← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hS : s.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  intro i j hij
  have hi : i.val < s.length := by rw [hCard]; exact i.isLt
  have hj : j.val < s.length := by rw [hCard]; exact j.isLt
  change s.getD i.val 0 ≤ s.getD j.val 0
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  exact hS.getElem_le_getElem_of_le hij

theorem ae_crossoverPinnedWeylChamberBridgePathLaw_closedChamber {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∀ᵐ p ∂(crossoverPinnedWeylChamberBridgePathLaw hT k : Measure L[k+1]), ∀ t, Monotone (p t) := by
  let A := {p : L[k+1] | ∀ t : unitInterval, Monotone (p t)}
  have hA : MeasurableSet A := by
    apply IsClosed.measurableSet
    have hEq : A = ⋂ (t : unitInterval), ⋂ (i : Fin (k+1)), ⋂ (j : Fin (k+1)), ⋂ (_ : i≤j),
        {p : L[k+1] | p t i ≤ p t j} := by
      ext p
      simp only [A,Set.mem_ofPred_eq,Set.mem_iInter,Monotone]
    rw [hEq]
    refine isClosed_iInter (fun t ↦ isClosed_iInter (fun i ↦ isClosed_iInter (fun j ↦
      isClosed_iInter (fun _ ↦ ?_))))
    exact isClosed_le ((continuous_apply i).comp (continuous_eval_const t))
      ((continuous_apply j).comp (continuous_eval_const t))
  rw [toMeasure_crossoverPinnedWeylChamberBridgePathLaw]
  apply (ae_map_iff (continuous_crossoverCholeskyConeSortedLogPath (k+1)).measurable.aemeasurable hA).mpr
  exact ae_of_all _ fun x t ↦ monotone_crossoverConeSortedLogSpectrum (crossoverCholeskyConeReadout (k+1) x t)

theorem existsUnique_crossoverWeylChamberBridgePathLaw_mesh {T : ℝ} (hT : 0<T) (k : ℕ) :
    ∃! μ : ProbabilityMeasure L[k+1], ∀ (n : ℕ) (t : Fin (n+1) → unitInterval)
      (h₀ : ∀ i, 0<t i) (h₁ : ∀ i, t i<1) (ht : StrictMono t),
      (μ : Measure L[k+1]).map (fun p i ↦ p (t i)) =
        (crossoverConeWeylChamberBridgeMeshLaw hT k n t h₀ h₁ ht).map (fun y i ↦ (y i).val) :=
  ⟨crossoverPinnedWeylChamberBridgePathLaw hT k,
    map_crossoverPinnedWeylChamberBridgePathLaw_mesh hT k,
    fun μ hμ ↦ eq_crossoverPinnedWeylChamberBridgePathLaw_of_mesh hT k μ hμ⟩

end NHBandPoisson
