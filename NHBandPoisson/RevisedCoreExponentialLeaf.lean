module

public import NHBandPoisson.RevisedCoreExponentialEnd
public import NHBandPoisson.RevisedCoreExponentialRing
public import NHBandPoisson.RevisedCorePowerLeaf

/-! Section 6.2 with exponential errors only. All three exceptional
probabilities can be charged to ε³. The estimate for the interval
comes from (6.7), and the two energy errors decay exponentially in W.
Since the source distance never exceeds W², all three estimates are
valid for the same exponential choice of ε. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


theorem revisedCore_exponential_cube {b d W r : ℝ} (hd : 0 < d) (hb : d ≤ b/3)
    (hw : 0 < W) (hr : r ≤ W^2) :
    Real.exp (-b*W) ≤ Real.exp (-d*r/W)^3 := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := (mul_le_mul_of_nonneg_left hr hd.le).trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg W))
  push_cast
  field_simp
  linarith

set_option maxHeartbeats 1500000 in
theorem revisedCore_exponential_large_leaf {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ C ≥ 0, ∀ᶠ W : ℕ in atTop, ∀ L r : ℕ, L ≤ W^2 → W ≤ r →
    ∀ (P : OpenPathPartition L) (j : P.Leaf) (i : Site W (P.leafLength j)),
    3*r ≤ i.1.val → i.1.val+3*r < P.leafLength j → ∀ w ∈ bulk δ,
    (∫⁻ X, ENNReal.ofReal (revisedCoreDifference P j i w X) ∂matrixLaw W L) ≤
      ENNReal.ofReal (C * Real.exp (-d*(r:ℝ)/W)) := by
  obtain ⟨d₀,hd₀,D,_,hEnd⟩ := revisedCore_exponential_end hδ hδ'
  obtain ⟨c,hc,u,hu,hO⟩ := direction_open_max_exponential hδ hδ'.le
  obtain ⟨q,hq,v,hv,hR⟩ := revisedCore_exponential_ring hδ hδ'
  let d := min d₀ (min (u/3) (v/3))
  have hd : 0 < d := by unfold d; positivity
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
  filter_upwards [hEnd,hO,hR,eventually_ge_atTop M,eventually_ge_atTop 2,
    revisedCore_absorb_polynomial 2 1 hu] with W hN hJ hT hM' hw hsize L r hL hr P j i hi hi' w hw'
  have hW : 1 ≤ W := by omega
  have hwp : 0 < (W:ℝ) := by positivity
  let ε := Real.exp (-d*(r:ℝ)/W)
  have hε : 0 < ε := Real.exp_pos _
  by_cases hs : ε ≤ 1/3
  swap
  · refine (revisedCore_leaf_crude hW P j i w).trans (ENNReal.ofReal_le_ofReal ?_)
    change revisedCoreCrude ≤ C * ε
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right hC hε.le)
  have hε' : ε ≤ 2 := by linarith
  have hl := P.leafStart_add_leafLength_le j
  have hn : W ≤ P.leafLength j := by omega
  have hn' : P.leafLength j ≤ W^2 := by omega
  have hr' : (r:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast (show r ≤ W^2 by omega)
  rw [one_mul] at hsize
  have hQ := hJ _ hn (le_trans (by exact_mod_cast hn') hsize) w hw'
  have hX := hT _ hn hn' w hw' L _ hl hL
  obtain ⟨hOp,hRg⟩ := direction_projective_laws W _ hW hn w
  have hdu : d ≤ u/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hdv : d ≤ v/3 := (min_le_right _ _).trans (min_le_right _ _)
  have ho := hOp.power_actions directionRefresh_openMatrixLaw hW hc.1 hc.2 hε hε' hB hcB
    (fun i a _ _ ↦ by
      refine le_trans (measure_mono ?_) ((hQ i).trans
        (ENNReal.ofReal_le_ofReal (revisedCore_exponential_cube hd hdu hwp hr')))
      exact fun _ h ↦ ⟨a,h⟩)
  have hg := (hRg L _ hl).power_actions directionRefresh_matrixLaw hW hq.1 hq.2 hε hε' hB hqB
    (fun i a ha ha' ↦ (hX i a ha ha').trans
      (ENNReal.ofReal_le_ofReal (revisedCore_exponential_cube hd hdv hwp hr')))
  have hde : Real.exp (-d₀*(r:ℝ)/W) ≤ ε :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)) hwp.le)
  have hEval (m : ℕ) (hm : W ≤ m) (hm' : m ≤ W^2) (h₂ : 2 ≤ m) (k : Fin m)
      (hk : r ≤ k.val) (hk' : k.val+r < m) (b : Fin 2) :=
    (hN m r hm hm' h₂ (by omega) w hw' k hk hk' b ε hde).mono hε hDB
  obtain ⟨a,b,hab⟩ := revisedCore_power_propagation hW hL hr (by omega)
    P j i hi hi' w hB' hε ho hg hEval
  have hRat (k : Fin (P.leafLength j)) :
      (∫⁻ Q, ENNReal.ofReal (probeMassRatio i k (pinnedRowCandidate Q w i))
        ∂openMatrixLaw W (P.leafLength j)) ≤ ENNReal.ofReal A := by
    refine (hM W _ hM' hW hn hn' w hw' i k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)))
  exact (revisedCore_comparison hW P j i a b w hA.le (by positivity) hε hs hRat hab).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))

end NHBandPoisson

