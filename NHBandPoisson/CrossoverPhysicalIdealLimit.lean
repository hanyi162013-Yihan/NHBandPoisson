module

public import NHBandPoisson.CrossoverPhysicalBorderComparison

/-! The exact cut reversal does not change the limit: its diagonal
correction has zero trace and vanishing Hilbert–Schmidt norm. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "N" => P⊕P
local notation "H" => Matrix P P ℂ
local notation "J[" l "]" => Fin (l+1)
local notation "I[" l "]" => J[l]×P
local notation "S[" l "]" => I[l]⊕I[l]
local notation "A[" l "]" => Matrix S[l] S[l] ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem ginibreComplexFrobeniusSq_crossoverIdealBalancedPhysical_sub {l : ℕ}
    (K K' : A[l]) (P₀ Q₀ : J[l]→H) :
    HS (crossoverIdealBalancedPhysical K P₀ Q₀-crossoverIdealBalancedPhysical K' P₀ Q₀)=HS (K-K') := by
  have h : crossoverIdealBalancedPhysical K P₀ Q₀-crossoverIdealBalancedPhysical K' P₀ Q₀=
      Matrix.fromBlocks (0:Matrix N N ℂ) 0 0 (K-K') := by
    ext (i|i) (j|j) <;> simp only [crossoverIdealBalancedPhysical,Matrix.sub_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,sub_self,Matrix.zero_apply]
  rw [h]
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
    norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,zero_add,add_zero]

theorem trace_crossoverBalancedCutKernel {l : ℕ} (X : H) (P₀ Q₀ : J[l]→H) (c : ℂ) :
    (crossoverBalancedCutKernel X P₀ Q₀ c).trace=0 := by
  simp only [crossoverBalancedCutKernel,ginibreTrace_fromBlocks,Matrix.trace_zero,zero_add]

theorem trace_crossoverBalancedCausalKernel {l : ℕ} (X : H) (P₀ Q₀ : J[l]→H) (c : ℂ) :
    (crossoverBalancedCausalKernel X P₀ Q₀ c).trace=0 := by
  simp only [crossoverBalancedCausalKernel,ginibreTrace_fromBlocks,Matrix.trace_zero,zero_add]

theorem tendsto_sub_det_crossoverIdealBalancedCut (l : ℕ→ℕ) (X : H)
    (P₀ Q₀ : ∀ n,J[l n]→H) (c : ℕ→ℂ) :
    let A n := crossoverBalancedCausalKernel X (P₀ n) (Q₀ n) (c n)
    let B n := crossoverBalancedCausalDiagonal X (P₀ n) (c n)
    let K n := crossoverBalancedCutKernel X (P₀ n) (Q₀ n) (c n)
    let D n := crossoverIdealBalancedPhysical (A n) (P₀ n) (Q₀ n)
    (∃ b≥(0:ℝ),∀ᶠ n in atTop,HS (D n)≤b) →
    Tendsto (fun n ↦ HS (B n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ (1+crossoverIdealBalancedPhysical (K n) (P₀ n) (Q₀ n)).det-(1+D n).det) atTop (𝓝 0) := by
  intro A B K D hBounds hB
  obtain ⟨b,hb,hD⟩ := hBounds
  let C n := crossoverIdealBalancedPhysical (A n+B n) (P₀ n) (Q₀ n)
  have hHS : Tendsto (fun n ↦ HS (C n-D n)) atTop (𝓝 0) := by
    refine hB.congr fun n ↦ ?_
    rw [show HS (C n-D n)=HS (A n+B n-A n) from
      ginibreComplexFrobeniusSq_crossoverIdealBalancedPhysical_sub _ _ _ _]
    rw [add_sub_cancel_left]
  have hC : ∀ᶠ n in atTop,HS (C n)≤2+2*b := by
    filter_upwards [hHS.eventually_le_const (by norm_num : (0:ℝ)<1),hD] with n hn hd
    have h := ginibreComplexFrobeniusSq_add_le (C n-D n) (D n)
    rw [sub_add_cancel] at h
    linarith only [h,hn,hd]
  have hTrC (n : ℕ) : (C n).trace=-(Fintype.card N:ℂ) := by
    simp only [C,trace_crossoverIdealBalancedPhysical,Matrix.trace_add,A,B,trace_crossoverBalancedCausalKernel,
      trace_crossoverBalancedCausalDiagonal,add_zero]
  have hTrD (n : ℕ) : (D n).trace=-(Fintype.card N:ℂ) := by
    simp only [D,trace_crossoverIdealBalancedPhysical,A,trace_crossoverBalancedCausalKernel,add_zero]
  have hTr : Tendsto (fun n ↦ (C n-D n).trace) atTop (𝓝 0) := by
    simpa only [Matrix.trace_sub,hTrC,hTrD,sub_self] using tendsto_const_nhds
  have hLimit := tendsto_sub_det_crossoverMesh_of_HS_trace C D hC
    (hD.mono fun n hn ↦ by linarith only [hn,hb])
    (Eventually.of_forall fun n ↦ by rw [hTrC,Complex.neg_re,Complex.natCast_re])
    (Eventually.of_forall fun n ↦ by rw [hTrD,Complex.neg_re,Complex.natCast_re])
    hHS hTr
  apply hLimit.congr
  intro n
  congr 1
  simp only [C,det_one_add_crossoverIdealBalancedPhysical]
  simpa only [A,B,K,add_assoc] using
    (det_crossoverBalancedCutBorder_eq_causal X (P₀ n) (Q₀ n) (c n) ((1/(l n+1:ℝ):ℝ):ℂ)).symm

theorem tendsto_det_crossoverIdealBalancedCut (l : ℕ→ℕ) (X : H)
    (P₀ Q₀ : ∀ n,J[l n]→H) (c : ℕ→ℂ) :
    let A n := crossoverBalancedCausalKernel X (P₀ n) (Q₀ n) (c n)
    let B n := crossoverBalancedCausalDiagonal X (P₀ n) (c n)
    let K n := crossoverBalancedCutKernel X (P₀ n) (Q₀ n) (c n)
    let D n := crossoverIdealBalancedPhysical (A n) (P₀ n) (Q₀ n)
    (∃ b≥(0:ℝ),∀ᶠ n in atTop,HS (D n)≤b) →
    Tendsto (fun n ↦ HS (B n)) atTop (𝓝 0) →
    ∀ z : ℂ,Tendsto (fun n ↦ (1+D n).det) atTop (𝓝 z) →
      Tendsto (fun n ↦ (1+crossoverIdealBalancedPhysical (K n) (P₀ n) (Q₀ n)).det) atTop (𝓝 z) := by
  intro A B K D hBounds hB z hz
  have h := tendsto_sub_det_crossoverIdealBalancedCut l X P₀ Q₀ c hBounds hB
  simpa only [A,B,D,sub_add_cancel,zero_add] using h.add hz

end NHBandPoisson
