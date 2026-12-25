module

public import NHBandPoisson.CrossoverGaussianChannelPrefixReadout
public import NHBandPoisson.CrossoverWickBridgeBlockReadout

/-! The joint interval statistic reads the retained cubic and all
complete-block prefixes at an ordered finite time grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverWickPrefixGridProjection {r : ℕ} (j : Fin (r+1)) (i : Fin r) : ℝ :=
  if i.val < j.val then 1 else 0

def crossoverChannelWickBlockLabels {I : Type*} [Fintype I] {K : Type*} {kept gap : ℕ}
    (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (p : Fin kept × K) (j : Fin 3) :
    Fin ((kept+gap)*Fintype.card I) :=
  crossoverInnovationChannelIndex I (kept+gap) (crossoverWickBlockOffset p.1 (a p.2 j), b p.2 j)

set_option maxHeartbeats 6800000 in
theorem crossoverWickVectorIntervalProjection_eq_retainedWickPrefix {I : Type*}
    [Fintype I] [DecidableEq I] {r kept gap : ℕ} (hd : 0<kept+gap) (L : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (b : K → Fin 3 → I) (c : K → ℝ)
    (ha : ∀ g ∈ B, ∀ j, a g j ≤ gap) (x : ℕ → ℝ) :
    let d := kept+gap
    let f := crossoverWickBlockJointVectorScore (Finset.univ ×ˢ B)
      (crossoverChannelWickBlockLabels (kept := kept) (gap := gap) a b)
      (fun p ↦ c p.2) (crossoverGaussianChannelBlockWeight d)
    let s := crossoverBlockGridIntervalStart L d t
    let m := crossoverBlockGridIntervalLength L d t
    crossoverWickVectorIntervalProjection (crossoverWickBridgeGridWeight L d t)
      crossoverWickPrefixGridProjection
      (fun i ↦ crossoverGaussianBlockIntervalSum f (s i) (m i) x) =
      (crossoverNormalizedChannelWickSumOn B a b c (crossoverRetainedWickSites L kept gap)
        (crossoverFiniteChannelInnovations I L x),
        fun j g ↦ crossoverCompleteBlockPrefixEval L d (t j) (fun i ↦ crossoverFiniteChannelInnovations I L x (i,g))) := by
  intro d f b₀ m
  let Z (i : Fin r) := crossoverGaussianBlockIntervalSum f (b₀ i) (m i) x
  let w := crossoverWickBridgeGridWeight L d t
  let A := @crossoverWickPrefixGridProjection r
  let s := (Real.sqrt L)⁻¹
  let h (j : Option I) (i : ℕ) := f (crossoverGaussianBlock (d*Fintype.card I) x i) j
  have hCoord (i : Fin r) (j : Option I) : w i*Z i j = s*(∑ k ∈ Finset.range (m i),h j (b₀ i+k)) := by
    let E := EuclideanSpace ℝ (Option I)
    let e : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Option I ↦ ℝ) j
    change w i*e (Z i)=_
    unfold Z crossoverGaussianBlockIntervalSum
    rw [map_smul,map_sum,smul_eq_mul]
    change w i*((Real.sqrt (m i:ℝ))⁻¹*∑ k : Fin (m i),h j (b₀ i+k.val))=_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ h j (b₀ i+k))]
    by_cases h₀ : m i=0
    · simp only [h₀,Finset.range_zero,Finset.sum_empty,mul_zero]
    · have hS : 0<Real.sqrt (m i:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀))
      have hEq : w i*(Real.sqrt (m i:ℝ))⁻¹=s := by
        change Real.sqrt ((m i:ℝ)/(L:ℝ))*(Real.sqrt (m i:ℝ))⁻¹=_
        rw [Real.sqrt_div (Nat.cast_nonneg _),div_eq_mul_inv,mul_right_comm,
          mul_inv_cancel₀ hS.ne',one_mul]
      rw [← mul_assoc,hEq]
  apply Prod.ext
  · change (∑ i, w i*Z i none)=_
    simp_rw [hCoord, ← Finset.mul_sum]
    change s*(∑ i : Fin r, ∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
      h none (crossoverBlockGridIntervalStart L d t i+k))=_
    rw [sum_crossoverBlockGridIntervals L d t ht h₀ h₁]
    unfold crossoverNormalizedChannelWickSumOn
    rw [crossoverRetainedChannelWickSum_eq_blocks B a b c ha]
    change s*(∑ k ∈ Finset.range (L/d),h none k)=s*(∑ j : Fin (L/d),h none j.val)
    rw [Fin.sum_univ_eq_sum_range (h none)]
  · funext j g
    change (∑ i, A j i*w i*Z i (some g))=_
    simp_rw [mul_assoc (A j _), hCoord, mul_left_comm (A j _), ← Finset.mul_sum]
    unfold A crossoverWickPrefixGridProjection
    simp only [ite_mul, one_mul, zero_mul]
    change s*(∑ i : Fin r, if i.val<j.val then
      ∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
        h (some g) (crossoverBlockGridIntervalStart L d t i+k) else 0)=_
    rw [sum_crossoverBlockGridIntervals_prefix L d t ht h₀,
      crossoverCompleteBlockPrefixEval_channel_eq_block_sums L hd]
    rfl

end NHBandPoisson
