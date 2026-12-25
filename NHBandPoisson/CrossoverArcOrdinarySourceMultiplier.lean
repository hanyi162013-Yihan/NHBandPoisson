module

public import NHBandPoisson.CrossoverArcSpatialSourceEnergy
public import NHBandPoisson.GinibreExtensiveLogDet

/-! The ordinary determinant product and the pin exponential have a
common finite logarithm. Its linear term is the source exponent used
for the regular-chart spatial potential comparison. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "G" => ComplexUnitary (Fin (k+1))

def crossoverArcOrdinarySourceLog {I : Type*} [Fintype I] (n W : ℕ) (t : ℝ)
    (Q : I→M) (H : I→ℂ) : ℂ :=
  (n:ℂ)*(∑ i, ginibreAffineDetLog ((t:ℂ) • Q i))-(W:ℂ)*(t:ℂ)*(∑ i, H i)

theorem exp_crossoverArcOrdinarySourceLog {I : Type*} [Fintype I]
    (n W : ℕ) (t : ℝ) (Q : I→M) (H : I→ℂ)
    (hQ : ∀ i, ‖(t:ℂ) • Q i‖≤1/2) :
    Complex.exp (crossoverArcOrdinarySourceLog n W t Q H)=
      (∏ i, ((1:M)+(t:ℂ) • Q i).det^n)*Complex.exp (-(W:ℂ)*(t:ℂ)*(∑ i, H i)) := by
  rw [crossoverArcOrdinarySourceLog,sub_eq_add_neg,Complex.exp_add,Finset.mul_sum,Complex.exp_sum]
  simp only [neg_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Complex.exp_nat_mul,(exp_and_norm_ginibreAffineDetLog _ (hQ i)).1]

theorem norm_crossoverArcOrdinarySourceLog_sub_trace_le {I : Type*} [Fintype I]
    (n W : ℕ) {t : ℝ} (ht : 0≤t) (Q : I→M) (H : I→ℂ)
    (hQ : ∀ i, ‖(t:ℂ) • Q i‖≤1/2) :
    ‖crossoverArcOrdinarySourceLog n W t Q H-
      (W:ℂ)*(t:ℂ)*(∑ i, ((Q i).trace-H i))‖≤
      2*(n:ℝ)*(∑ i, ginibreComplexFrobeniusSq ((t:ℂ) • Q i))+
        |(n:ℝ)-(W:ℝ)| * t*(∑ i, ‖(Q i).trace‖) := by
  let E (i : I) := (t:ℂ) • Q i
  have hE (i : I) : (E i).trace=(t:ℂ)*(Q i).trace :=
    Matrix.trace_smul _ _
  have hEq : crossoverArcOrdinarySourceLog n W t Q H-
      (W:ℂ)*(t:ℂ)*(∑ i, ((Q i).trace-H i))=
        (n:ℂ)*(∑ i, (ginibreAffineDetLog (E i)-(E i).trace))+
          ((n:ℂ)-(W:ℂ))*(t:ℂ)*(∑ i, (Q i).trace) := by
    unfold crossoverArcOrdinarySourceLog
    simp only [Finset.sum_sub_distrib,hE,← Finset.mul_sum]
    ring
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_natCast]
    refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦
        (exp_and_norm_ginibreAffineDetLog _ (hQ i)).2)) (Nat.cast_nonneg n))).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  · rw [← Complex.ofReal_natCast n,← Complex.ofReal_natCast W,← Complex.ofReal_sub,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem norm_crossoverArcOrdinarySourceLog_translate_le {I : Type*} [Fintype I]
    (n W : ℕ) {t : ℝ} (ht : 0≤t) (D A : M) (F S R V : I→M) (U : I→G) (a : I→ℂ)
    (hTrace : A.trace=D.trace) (hF₀ : ∀ i, IsUnit (F i).det)
    {B : ℝ} (hB : 1≤B) (hD : ‖D‖≤B) (hA : ‖A‖≤B)
    (hDa : ∀ i, ‖D-a i • (1:M)‖≤B) (hAa : ∀ i, ‖A-a i • (1:M)‖≤B)
    (hF : ∀ i, ‖F i‖≤B) (hU : ∀ i, ‖(U i).val‖≤1) (hV : ∀ i, ‖V i‖≤B) :
    let D' (i : I) := D-a i • (1:M)
    let A' (i : I) := A-a i • (1:M)
    let Q (i : I) := R i*D*V i*Dᴴ*(U i).valᴴ
    let Q' (i : I) := R i*D' i*V i*(D' i)ᴴ*(U i).valᴴ
    let H (i : I) := (Aᴴ*F i*A*(S i)⁻¹).trace
    let H' (i : I) := ((A' i)ᴴ*F i*A' i*(S i)⁻¹).trace
    (∀ i, ‖(t:ℂ) • Q i‖≤1/2) → (∀ i, ‖(t:ℂ) • Q' i‖≤1/2) →
    ‖crossoverArcOrdinarySourceLog n W t Q' H'-crossoverArcOrdinarySourceLog n W t Q H‖≤
      2*(n:ℝ)*(∑ i : I, (ginibreComplexFrobeniusSq ((t:ℂ) • Q i)+
        ginibreComplexFrobeniusSq ((t:ℂ) • Q' i)))+
      |(n:ℝ)-(W:ℝ)| * t*(∑ i, (‖(Q i).trace‖+‖(Q' i).trace‖))+
      (W:ℝ)*t*(2*(k+1:ℝ)*B^3)*
        (∑ i, (‖R i-1‖+‖V i-(U i).val‖+‖(S i)⁻¹-(F i)⁻¹‖)) := by
  intro D' A' Q Q' H H' hQ hQ'
  let x := crossoverArcOrdinarySourceLog n W t Q' H'
  let y := (W:ℂ)*(t:ℂ)*∑ i, ((Q' i).trace-H' i)
  let z := (W:ℂ)*(t:ℂ)*∑ i, ((Q i).trace-H i)
  let w := crossoverArcOrdinarySourceLog n W t Q H
  have hx := norm_crossoverArcOrdinarySourceLog_sub_trace_le n W ht Q' H' hQ'
  have hw := norm_crossoverArcOrdinarySourceLog_sub_trace_le n W ht Q H hQ
  change ‖x-y‖≤_ at hx
  change ‖w-z‖≤_ at hw
  have hy : ‖y-z‖≤(W:ℝ)*t*(2*(k+1:ℝ)*B^3)*
      (∑ i, (‖R i-1‖+‖V i-(U i).val‖+‖(S i)⁻¹-(F i)⁻¹‖)) := by
    unfold y z
    rw [← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg ht,
      mul_assoc ((W:ℝ)*t)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg W) ht)
    have hSite (i : I) :
        (Q i).trace-H i=crossoverSpatialPrelimitExponent D A (F i) (S i) (R i) (V i) (U i) := by
      unfold Q H crossoverSpatialPrelimitExponent
      rw [Matrix.trace_mul_comm _ (U i).valᴴ]
      noncomm_ring
    have hSite' (i : I) : (Q' i).trace-H' i=
        crossoverSpatialPrelimitExponent (D' i) (A' i) (F i) (S i) (R i) (V i) (U i) := by
      unfold Q' H' crossoverSpatialPrelimitExponent
      rw [Matrix.trace_mul_comm _ (U i).valᴴ]
      noncomm_ring
    simp only [hSite,hSite']
    simpa only [Nat.cast_add,Nat.cast_one] using
      norm_sum_crossoverSpatialPrelimitExponent_translate_le D A F S R V U a hTrace
        hF₀ hB hD hA hDa hAa hF hU hV
  change ‖x-w‖≤_
  rw [show x-w=(x-y)+(y-z)-(w-z) by ring]
  have h := (norm_sub_le ((x-y)+(y-z)) (w-z)).trans
    (add_le_add ((norm_add_le (x-y) (y-z)).trans (add_le_add hx hy)) hw)
  refine h.trans_eq ?_
  simp only [Finset.sum_add_distrib]
  ring

end NHBandPoisson
