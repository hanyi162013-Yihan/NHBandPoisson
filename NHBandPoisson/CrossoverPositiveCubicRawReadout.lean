module

public import NHBandPoisson.CrossoverAdjacentRawWickReadout
public import NHBandPoisson.CrossoverPositiveFrameWickReadout
public import NHBandPoisson.CrossoverPositiveTraceEntryReadout

/-! The raw cubic of the positive chart has both the original Taylor
coordinate expansion and the closed trace-walk expansion. -/

@[expose] public noncomputable section

open Polynomial
open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "J[" k "]" => (Fin 2×K[k])
local notation "E[" k "]" => EuclideanSpace ℝ J[k]
local notation "B[" k "]" => CrossoverCubicWickComponent k
local notation "A[" k "]" => (Fin 3→J[k])×(Fin 3→Fin 2)

theorem re_mul_prod_sum_real_expand_three (c : ℂ) (a : Fin 3→Fin 2→ℂ) (x : Fin 3→Fin 2→ℝ) :
    (c*(∏ i,∑ j,a i j*(x i j:ℂ))).re=
      ∑ b : Fin 3→Fin 2,(c*(∏ i,a i (b i))).re*(∏ i,x i (b i)) := by
  rw [Fintype.prod_sum,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have h : (∏ i,(x i (b i):ℂ))=(((∏ i,x i (b i)):ℝ):ℂ) :=
    (Complex.ofReal_prod _ _).symm
  rw [h,← mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem sum_fin_three_two_choices (f : (Fin 3→Fin 2)→ℝ) :
    (∑ b,f b)=∑ u : Fin 2,∑ v : Fin 2,∑ w : Fin 2,f ![u,v,w] := by
  let e : (Fin 3→Fin 2) ≃ Fin 2×(Fin 2×Fin 2) :=
    { toFun := fun b ↦ (b 0,b 1,b 2)
      invFun := fun p ↦ ![p.1,p.2.1,p.2.2]
      left_inv := fun b ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  calc
    _ = ∑ p : Fin 2×(Fin 2×Fin 2),f (e.symm p) := by
      apply Fintype.sum_equiv e
      intro b
      rw [e.symm_apply_apply]
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

private theorem crossoverFrameComplexComponent_pair_eq_real_sum {k : ℕ}
    (z : E[k]) (a : J[k]) :
    crossoverFrameComplexComponent (crossoverAdjacentFrameInput (ginibreFramePairComponentMap k z) a.1) a.2=
      ∑ b : Fin 2,crossoverOrientedComponentRealWeight a.2 b*
        (z (a.1,crossoverOrientedComponentRealLabel a.2 b):ℂ) := by
  let W : EuclideanSpace ℝ (K[k]×Fin 2) := WithLp.toLp 2 (fun p ↦ z (p.2,p.1))
  have h : crossoverFrameComplexComponent (crossoverAdjacentFrameInput (ginibreFramePairComponentMap k z) a.1) a.2=
      crossoverAdjacentOrientedReadout a W := by
    rcases a with ⟨t,p⟩
    fin_cases t <;> rfl
  rw [h,crossoverAdjacentOrientedReadout_eq_real_sum]

set_option maxHeartbeats 6000000 in
theorem crossoverAdjacentRawCubic_frame_eq_coefficient {k : ℕ} (q : ℝ) (z : E[k]) :
    let H := ginibreFramePairComponentMap k z
    crossoverAdjacentRawCubic (crossoverCubicWickComponentCoefficient q)
      crossoverFrameWickComponentLag crossoverFrameWickComponentLabel z=
      ((crossoverFrameChartActionPolynomial q H.2 H.1).coeff 3).trace.re := by
  intro H
  have h := congrArg Complex.re (ofReal_trace_re_coeff_crossoverFrameChartActionPolynomial_three_eq_balanced_sum
    (k:=k) q H)
  rw [Complex.ofReal_re] at h
  rw [h]
  unfold crossoverAdjacentRawCubic
  simp only [Fintype.sum_prod_type,Complex.re_sum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  let b : A[k] := (b₁,b₂)
  let r := crossoverFrameCubicComplexIndex b
  let c := crossoverFrameCubicComplexWeight k q b
  let a (i : Fin 3) := crossoverOrientedComponentRealWeight (r i).2
  let x (i : Fin 3) (d : Fin 2) := z ((r i).1,crossoverOrientedComponentRealLabel (r i).2 d)
  change (∑ u : Fin 2,∑ v : Fin 2,∑ w : Fin 2,crossoverCubicWickComponentCoefficient q (b,u,v,w)*
    (∏ i,x i (![u,v,w] i)))=
    (if crossoverFrameCubicBalanced r then c*crossoverFrameCubicComplexMonomial r H else 0).re
  by_cases hb : crossoverFrameCubicBalanced r
  · have hm : crossoverFrameCubicComplexMonomial r H=∏ i,∑ d,a i d*(x i d:ℂ) := by
      unfold crossoverFrameCubicComplexMonomial
      exact Finset.prod_congr rfl fun i _ ↦ crossoverFrameComplexComponent_pair_eq_real_sum z (r i)
    rw [ite_eq_left hb,hm,re_mul_prod_sum_real_expand_three,sum_fin_three_two_choices]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    have hc : crossoverCubicWickComponentCoefficient q (b,a,d,e)=
        (c*(∏ i,crossoverOrientedComponentRealWeight (r i).2 (![a,d,e] i))).re := by
      unfold crossoverCubicWickComponentCoefficient
      change (if crossoverFrameCubicBalanced r then
        (c*crossoverOrientedComponentRealWeight (r 0).2 a*
          crossoverOrientedComponentRealWeight (r 1).2 d*crossoverOrientedComponentRealWeight (r 2).2 e).re
        else 0)=_
      rw [ite_eq_left hb,Fin.prod_univ_three]
      change (c*crossoverOrientedComponentRealWeight (r 0).2 a*
          crossoverOrientedComponentRealWeight (r 1).2 d*crossoverOrientedComponentRealWeight (r 2).2 e).re=
        (c*(crossoverOrientedComponentRealWeight (r 0).2 a*
          crossoverOrientedComponentRealWeight (r 1).2 d*crossoverOrientedComponentRealWeight (r 2).2 e)).re
      simp only [mul_assoc]
    rw [hc]
  · have hc (u v w : Fin 2) : crossoverCubicWickComponentCoefficient q (b,u,v,w)=0 := by
      unfold crossoverCubicWickComponentCoefficient
      exact ite_eq_right hb
    simp only [hc,zero_mul,Finset.sum_const_zero,ite_eq_right hb,Complex.zero_re]

abbrev CrossoverPositiveCubicWordTerm (k : ℕ) :=
  (Fin 3→Fin 6)×(Fin 3→Fin k)×(Fin 3→Fin 2)

def crossoverPositiveCubicWordCoefficient {k : ℕ} (t : CrossoverPositiveCubicWordTerm k) : ℝ :=
  let Q := (crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff
  let u := t.2.1
  ((Q (crossoverPositiveWordTuple t.1):ℂ)*
    (∏ i,crossoverPositiveWordEntryWeight (t.1 i) (u i) (u (i+1)) (t.2.2 i))).re

def crossoverPositiveCubicWordIndex {k : ℕ} (t : CrossoverPositiveCubicWordTerm k) (i : Fin 3) :
    Fin 2×GinibreHermitianComponent k :=
  crossoverPositiveWordEntryIndex (t.1 i) (t.2.1 i) (t.2.1 (i+1)) (t.2.2 i)

theorem crossoverAdjacentRawCubic_word_eq_coefficient {k : ℕ} (z : E[k]) :
    let H := ginibreFramePairComponentMap k z
    crossoverAdjacentRawCubic (crossoverPositiveCubicWordCoefficient (k:=k+1))
      (fun t i ↦ (crossoverPositiveCubicWordIndex t i).1)
      (fun t i ↦ (crossoverPositiveCubicWordIndex t i).2) z=
      ((crossoverFrameChartActionPolynomial 0 H.2 H.1).coeff 3).trace.re := by
  intro H
  rw [trace_coeff_crossoverFrameChartActionPolynomial_critical_walk_sum H.2 H.1 2 (by decide)]
  unfold crossoverAdjacentRawCubic
  simp only [Fintype.sum_prod_type,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have h (i : Fin 3) := crossoverPositiveFrameWordLetters_eq_real_readout z (w i) (u i) (u (i+1))
  simp only [H,h,crossoverPositiveCubicWordCoefficient,crossoverPositiveCubicWordIndex]
  exact (re_mul_prod_sum_real_expand_three
    ((crossoverPositiveCriticalActionWordPolynomial.coeff 3).coeff (crossoverPositiveWordTuple w):ℂ)
    (fun i b ↦ crossoverPositiveWordEntryWeight (w i) (u i) (u (i+1)) b)
    (fun i b ↦ z (crossoverPositiveWordEntryIndex (w i) (u i) (u (i+1)) b))).symm

end NHBandPoisson
