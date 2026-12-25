module

public import NHBandPoisson.RevisedCorePowerPropagation
public import NHBandPoisson.PoissonDirectionPower

/-! Uniform first moments for an arbitrary leaf of an open path
partition of the ring. The leading constant and exponential rate
are fixed before the order of the polynomial remainder. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W L r : ℕ}

def revisedCoreCrude := 3 + 2 * revisedCoreMoment

theorem revisedCoreCrude_pos : 0 < revisedCoreCrude := by
  have := revisedCoreMoment_pos
  unfold revisedCoreCrude
  positivity

theorem revisedCore_leaf_crude (hW : 0 < W) (P : OpenPathPartition L)
    (j : P.Leaf) (i : Site W (P.leafLength j)) (w : ℂ) :
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal revisedCoreCrude := by
  have hm := (measurable_revisedCoreNorm (Function.Embedding.refl _) i i.1 w).comp
    (measurePreserving_revisedCoreLeaf W P j).measurable
  refine (revisedCore_interpolate (matrixLaw W L) _ _ (fun _ ↦ 0) (fun _ ↦ 0) _
    (revisedCoreNorm_nonneg _ _ _ _) (fun _ ↦ revisedCoreNorm_nonneg _ _ _ _ _)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (measurable_revisedCoreNorm _ _ _ _) hm measurable_const measurable_const
    (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1) zero_lt_one
    (revisedCoreNorm_ring_moment hW P j i w) (revisedCoreNorm_leaf_moment hW P j i w)
    (by simp) (by simp) (revisedCoreDifference_le P j i w) univ (by simp)
    (fun _ h ↦ (h trivial).elim)).trans_eq ?_
  unfold revisedCoreCrude
  congr 1
  ring

set_option maxHeartbeats 1250000 in
theorem revisedCore_large_leaf :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ d > 0, ∃ C ≥ 0, ∀ K : ℕ, ∃ M : ℕ,
    ∀ W L r : ℕ, M ≤ W → 1 ≤ W → L ≤ W^2 → W ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * revisedCorePowerTolerance W r K d) := by
  intro δ hδ hδ'
  obtain ⟨d,hd,D,hD,hEnd⟩ := revisedCore_power_end_decay revisedCore_power_open δ hδ hδ'
  obtain ⟨c,hc,hO⟩ := revisedCore_power_open δ hδ hδ'
  obtain ⟨q,hq,hR⟩ := revisedCore_power_ring δ hδ hδ'
  obtain ⟨A,hA,t,ht,M,hM⟩ := poisson_path_ratios.1 δ hδ hδ'
  let B := max (max 1 D) (max (3*directionBound c) (3*directionBound q))
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hDB : D ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hcB : 3*directionBound c ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hqB : 3*directionBound q ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let C := max (3 * revisedCoreCrude) (revisedCoreConstant A (16*B))
  have hC : 3 * revisedCoreCrude ≤ C := le_max_left _ _
  have h₀ := revisedCoreCrude_pos
  refine ⟨d,hd,C,le_trans (by positivity) hC,?_⟩
  intro K
  obtain ⟨N,hN⟩ := hEnd K
  obtain ⟨J,hJ⟩ := hO (K*3)
  obtain ⟨T,hT⟩ := hR (K*3)
  refine ⟨max 2 (max (max M N) (max J T)),?_⟩
  intro W L r hw hW hL hr P j i hi hi' w hw'
  let ε := revisedCorePowerTolerance W r K d
  have hε : 0 < ε := revisedCorePowerTolerance_pos _ _ _ _
  by_cases hs : ε ≤ 1/3
  swap
  · refine (revisedCore_leaf_crude hW P j i w).trans (ENNReal.ofReal_le_ofReal ?_)
    change revisedCoreCrude ≤ C * ε
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right hC hε.le)
  have hε' : ε ≤ 2 := by linarith
  have hl := P.leafStart_add_leafLength_le j
  have hn : W ≤ P.leafLength j := by omega
  have hn' : P.leafLength j ≤ W^2 := by omega
  have hQ := hJ W _ (by omega) hW hn hn' w hw'
  have hX := hT W _ (by omega) hW hn hn' w hw' L _ hl hL
  obtain ⟨hOp,hRg⟩ := direction_projective_laws W _ hW hn w
  have hb := ENNReal.ofReal_le_ofReal (revisedCorePowerTolerance_cube W r K d)
  have ho := hOp.power_actions directionRefresh_openMatrixLaw hW hc.1 hc.2 hε hε' hB hcB
    (fun i a _ _ ↦ (hQ i a).trans hb)
  have hg := (hRg L _ hl).power_actions directionRefresh_matrixLaw hW hq.1 hq.2 hε hε' hB hqB
    (fun i a ha ha' ↦ (hX i a ha ha').trans hb)
  have hEval (m : ℕ) (hm : W ≤ m) (hm' : m ≤ W^2) (h₂ : 2 ≤ m) (k : Fin m)
      (hk : r ≤ k.val) (hk' : k.val+r < m) (b : Fin 2) :=
    (hN W m r (by omega) hW hm hm' h₂ (by omega) w hw' k hk hk' b).mono hε hDB
  obtain ⟨a,b,hab⟩ := revisedCore_power_propagation hW hL hr (by omega)
    P j i hi hi' w hB' hε ho hg hEval
  have hRat (k : Fin (P.leafLength j)) :
      (∫⁻ Q, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate Q w i))
        ∂openMatrixLaw W (P.leafLength j)) ≤ ENNReal.ofReal A := by
    refine (hM W _ (by omega) hW hn hn' w hw' i k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)))
  exact (revisedCore_comparison hW P j i a b w hA.le (by positivity) hε hs hRat hab).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))

end NHBandPoisson
