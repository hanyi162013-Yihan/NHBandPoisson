module

public import NHBandPoisson.CrossoverCompactBridgeLoopSupport
public import NHBandPoisson.CrossoverSourceCompactPathTraceZero
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Weak convergence to paths valued in the unitary group gives
compact tightness inside the invertible matrix paths. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k × Fin k)
local notation "P[" k "]" => C(unitInterval, E[k])

def crossoverSourceCompactMatrixDecode (k : ℕ) : E[k] →L[ℂ] M[k] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.of (fun i b ↦ x (i,b))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

def crossoverSourceCompactPathDecode {k : ℕ} (f : P[k]) : C(unitInterval, M[k]) :=
  (⟨crossoverSourceCompactMatrixDecode k, (crossoverSourceCompactMatrixDecode k).continuous⟩ : C(E[k], M[k])).comp f

theorem crossoverSourceCompactMatrixDecode_unitary {k : ℕ} (g : G[k]) :
    crossoverSourceCompactMatrixDecode k (crossoverCompactUnitaryEmbedding g) = g.val := rfl

private theorem norm_det_crossoverSourceCompact_unitary {k : ℕ} (g : G[k]) : ‖g.val.det‖ = 1 := by
  have h : g.valᴴ * g.val = 1 := Unitary.star_mul_self_of_mem g.property
  have hD : star g.val.det * g.val.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h, Matrix.det_one]
  have hN := congrArg (fun z : ℂ ↦ ‖z‖) hD
  simp only [norm_mul, norm_star, norm_one] at hN
  nlinarith only [hN, norm_nonneg g.val.det]

set_option maxHeartbeats 3800000 in
theorem exists_crossoverSourceCompact_tight_invertible_paths
    (k : ℕ) {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] (ν : ∀ j, Measure (Ω j))
    [∀ j, IsProbabilityMeasure (ν j)] (g : ∀ j, Ω j → P[k]) (hg : ∀ j, Measurable (g j))
    (Q : ProbabilityMeasure P[k])
    (hWeak : Tendsto (fun j ↦ observationLaw (ν j) (hg j)) atTop (𝓝 Q))
    (hQ : ∀ᵐ f ∂(Q : Measure P[k]), ∀ y, f y ∈ range (crossoverCompactUnitaryEmbedding (k := k))) :
    ∀ q > 0, ∃ K : Set C(unitInterval, M[k]), IsCompact K ∧
      (∀ u ∈ K, ∀ y, IsUnit (u y)) ∧
      ∀ᶠ j in atTop, (ν j).real {x | crossoverSourceCompactPathDecode (g j x) ∉ K} ≤ q := by
  intro q hq
  let μ (j : ℕ) := observationLaw (ν j) (hg j)
  let L := crossoverSourceCompactMatrixDecode k
  let d (f : P[k]) (y : unitInterval) := ‖(L (f y)).det‖
  have hd : Continuous (fun p : P[k] × unitInterval ↦ d p.1 p.2) := by
    unfold d
    have hEval : Continuous (fun p : P[k] × unitInterval ↦ p.1 p.2) := continuous_eval
    have hDet : Continuous (fun A : M[k] ↦ A.det) := by fun_prop
    exact (hDet.comp (L.continuous.comp hEval)).norm
  let A : Set P[k] := {f | ∀ y, (1 / 2 : ℝ) ≤ d f y}
  have hA : IsClosed A := by
    have hEq : A = ⋂ y : unitInterval, {f : P[k] | (1 / 2 : ℝ) ≤ d f y} := by ext f; simp [A]
    rw [hEq]
    exact isClosed_iInter fun y ↦ isClosed_le continuous_const
      (hd.comp (continuous_id.prodMk continuous_const))
  let B : Set P[k] := Prod.fst '' {p : P[k] × unitInterval | d p.1 p.2 ≤ (1 / 2 : ℝ)}
  have hB : IsClosed B := isClosedMap_fst_of_compactSpace _ (isClosed_le hd continuous_const)
  have hAB : Aᶜ ⊆ B := by
    intro f hf
    have hF : ¬ ∀ y, (1 / 2 : ℝ) ≤ d f y := hf
    push Not at hF
    obtain ⟨y, hy⟩ := hF
    exact ⟨(f,y), hy.le, rfl⟩
  have hZero : (Q : Measure P[k]) B = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hQ] with f hf
    rintro ⟨⟨v,y⟩, hv, rfl⟩
    obtain ⟨w, hw⟩ := hf y
    change ‖(L (v y)).det‖ ≤ (1 / 2 : ℝ) at hv
    rw [← hw, crossoverSourceCompactMatrixDecode_unitary, norm_det_crossoverSourceCompact_unitary] at hv
    norm_num at hv
  have hFrontier : (Q : Measure P[k]) (frontier B) = 0 := by
    refine measure_mono_null ?_ hZero
    calc
      frontier B ⊆ closure B := frontier_subset_closure
      _ = B := hB.closure_eq
  have hNear : Tendsto (fun j ↦ (μ j : Measure P[k]) B) atTop (𝓝 0) := by
    rw [← hZero]
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hFrontier
  let q₀ := ENNReal.ofReal (q / 2)
  have hq₀ : 0 < q₀ := ENNReal.ofReal_pos.mpr (half_pos hq)
  let S : Set (ProbabilityMeasure P[k]) := insert Q (range μ)
  have hS : IsCompact S := hWeak.isCompact_insert_range
  have hTight := isTightMeasureSet_of_isCompact_closure hS.closure
  obtain ⟨K₀, hK₀, hTail₀⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight q₀ hq₀
  have hTail (j : ℕ) : (μ j : Measure P[k]) (K₀ᶜ) ≤ q₀ :=
    hTail₀ _ ⟨μ j, mem_insert_of_mem _ (mem_range_self j), rfl⟩
  let K := crossoverSourceCompactPathDecode '' (K₀ ∩ A)
  have hDecode : Continuous (crossoverSourceCompactPathDecode (k := k)) :=
    (⟨crossoverSourceCompactMatrixDecode k, (crossoverSourceCompactMatrixDecode k).continuous⟩ : C(E[k], M[k])).continuous_postcomp
  refine ⟨K, (hK₀.inter_right hA).image hDecode, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ y
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
    have hp : 0 < ‖(L (f y)).det‖ := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le (hf.2 y)
    exact norm_pos_iff.mp hp
  filter_upwards [hNear.eventually_le_const hq₀] with j hj
  have hSet : {x | crossoverSourceCompactPathDecode (g j x) ∉ K} ⊆ (g j) ⁻¹' (K₀ᶜ ∪ B) := by
    intro x hx
    by_contra h
    have hU : g j x ∉ K₀ᶜ ∪ B := h
    have hKx : g j x ∈ K₀ := by
      by_contra h'
      exact hU (Or.inl h')
    exact hx ⟨g j x, ⟨hKx, by
      by_contra hgA
      exact hU (Or.inr (hAB hgA))⟩, rfl⟩
  have hUnion : (ν j) ({x | crossoverSourceCompactPathDecode (g j x) ∉ K}) ≤ ENNReal.ofReal q := by
    calc
      _ ≤ (ν j) ((g j) ⁻¹' (K₀ᶜ ∪ B)) := measure_mono hSet
      _ = (μ j : Measure P[k]) (K₀ᶜ ∪ B) := by
        change _ = (ν j).map (g j) _
        rw [Measure.map_apply (hg j) (hK₀.isClosed.measurableSet.compl.union hB.measurableSet)]
      _ ≤ (μ j : Measure P[k]) K₀ᶜ + (μ j : Measure P[k]) B := measure_union_le _ _
      _ ≤ q₀ + q₀ := add_le_add (hTail j) hj
      _ = _ := by rw [← ENNReal.ofReal_add (half_pos hq).le (half_pos hq).le, add_halves]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUnion).trans_eq (ENNReal.toReal_ofReal hq.le)

end NHBandPoisson
