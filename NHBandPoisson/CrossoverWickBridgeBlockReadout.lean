module

public import NHBandPoisson.CrossoverWickBlockIntervalProjection
public import NHBandPoisson.CrossoverGaussianCompleteBlockBridge

/-! The cubic and linear block projection is exactly the retained
cyclic Wick sum paired with the complete-block Gaussian bridge
evaluated at the time grid. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

def crossoverWickBridgeGridProjection {r : ℕ} (t : Fin (r+1) → unitInterval)
    (j : Fin (r+1)) (i : Fin r) : ℝ :=
  (if i.val<j.val then 1 else 0)-(t j:ℝ)

def crossoverWickBridgeGridWeight {r : ℕ} (L d : ℕ) (t : Fin (r+1) → unitInterval)
    (i : Fin r) : ℝ :=
  Real.sqrt ((crossoverBlockGridIntervalLength L d t i:ℝ)/(L:ℝ))

set_option maxHeartbeats 2000000 in
theorem crossoverWickIntervalProjection_eq_retainedWickBridge
    {r kept gap : ℕ} (hd : 0<kept+gap) (L : ℕ)
    (t : Fin (r+1) → unitInterval) (ht : Monotone t) (h₀ : t 0=0) (h₁ : t (Fin.last r)=1)
    {K : Type*} (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ)
    (ha : ∀ b∈B, ∀ j, a b j≤gap) (x : ℕ → ℝ) :
    let d := kept+gap
    let f := crossoverWickBlockJointScore (Finset.univ ×ˢ B)
      (fun p : Fin kept × K ↦ fun j ↦ crossoverWickBlockOffset (gap:=gap) p.1 (a p.2 j))
      (fun p ↦ c p.2) (fun _ : Fin d ↦ 1)
    let b := crossoverBlockGridIntervalStart L d t
    let m := crossoverBlockGridIntervalLength L d t
    crossoverWickIntervalProjection (crossoverWickBridgeGridWeight L d t)
      (crossoverWickBridgeGridProjection t) (fun i ↦ crossoverGaussianBlockIntervalSum f (b i) (m i) x) =
      (crossoverNormalizedWickSumOn B a c (crossoverRetainedWickSites L kept gap) (crossoverFiniteInnovations L x),
        fun j ↦ crossoverCompleteBlockBridgeEval L d (t j) (crossoverFiniteInnovations L x)) := by
  intro d f b m
  let Z (i : Fin r) := crossoverGaussianBlockIntervalSum f (b i) (m i) x
  let w := crossoverWickBridgeGridWeight L d t
  let A := crossoverWickBridgeGridProjection t
  let s := (Real.sqrt L)⁻¹
  let h (j : Fin 2) (i : ℕ) := f (crossoverGaussianBlock d x i) j
  have hCoord (i : Fin r) (j : Fin 2) :
      w i*Z i j=s*(∑ k ∈ Finset.range (m i),h j (b i+k)) := by
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j
    change w i*e (Z i)=_
    unfold Z crossoverGaussianBlockIntervalSum
    rw [map_smul,map_sum,smul_eq_mul]
    change w i*((Real.sqrt (m i:ℝ))⁻¹*∑ k : Fin (m i),h j (b i+k.val))=_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ h j (b i+k))]
    by_cases h₀ : m i=0
    · simp only [h₀,Finset.range_zero,Finset.sum_empty,mul_zero]
    · have hS : 0<Real.sqrt (m i:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀))
      have hEq : w i*(Real.sqrt (m i:ℝ))⁻¹=s := by
        change Real.sqrt ((m i:ℝ)/(L:ℝ))*(Real.sqrt (m i:ℝ))⁻¹=_
        rw [Real.sqrt_div (Nat.cast_nonneg _),div_eq_mul_inv,mul_right_comm,
          mul_inv_cancel₀ hS.ne',one_mul]
      rw [← mul_assoc,hEq]
  apply Prod.ext
  · change (∑ i, w i*Z i 0)=_
    simp_rw [hCoord,← Finset.mul_sum]
    change s*(∑ i : Fin r, ∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
      h 0 (crossoverBlockGridIntervalStart L d t i+k))=_
    rw [sum_crossoverBlockGridIntervals L d t ht h₀ h₁]
    unfold crossoverNormalizedWickSumOn
    rw [crossoverRetainedWickSum_eq_blocks B a c ha]
    change s*(∑ k ∈ Finset.range (L/d),h 0 k)=s*(∑ j : Fin (L/d),h 0 j.val)
    rw [Fin.sum_univ_eq_sum_range (h 0)]
  · funext j
    change (∑ i, A j i*w i*Z i 1)=_
    simp_rw [mul_assoc (A j _),hCoord,mul_left_comm (A j _),← Finset.mul_sum]
    have hSplit : (∑ i, A j i*(∑ k ∈ Finset.range (m i),h 1 (b i+k))) =
        (∑ i : Fin r, if i.val<j.val then (∑ k ∈ Finset.range (m i),h 1 (b i+k)) else 0)-
          (t j:ℝ)*(∑ i : Fin r, ∑ k ∈ Finset.range (m i),h 1 (b i+k)) := by
      simp only [A,crossoverWickBridgeGridProjection,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    rw [hSplit]
    change s*((∑ i : Fin r, if i.val<j.val then
        (∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
          h 1 (crossoverBlockGridIntervalStart L d t i+k)) else 0)-
      (t j:ℝ)*(∑ i : Fin r, ∑ k ∈ Finset.range (crossoverBlockGridIntervalLength L d t i),
        h 1 (crossoverBlockGridIntervalStart L d t i+k)))=_
    rw [sum_crossoverBlockGridIntervals_prefix L d t ht h₀,sum_crossoverBlockGridIntervals L d t ht h₀ h₁]
    exact (crossoverCompleteBlockBridgeEval_eq_block_sums L hd (t j) x).symm

end NHBandPoisson
