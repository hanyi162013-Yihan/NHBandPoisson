module

public import NHBandPoisson.CrossoverSourcePositiveTaperedCross

/-! The three-point summation by parts turns the local edge estimates
into the bound on the whole tapered scalar-source cross term. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "g" => frameMassIncrement
local notation "S" => frameMassThreePointAverage
local notation "K" => (48*(Fintype.card I:ℝ))

private theorem sum_crossoverSourcePositive_taper_quartic (e : Equiv.Perm J) (r : J → ℝ) :
    (∑ i, (r i*(r (e.symm i)+r i+r (e i)))^2) ≤ 9*∑ i, (r i)^4 := by
  have hPoint (i : J) : (r i*(r (e.symm i)+r i+r (e i)))^2 ≤
      (3/2:ℝ)*((r (e.symm i))^4+4*(r i)^4+(r (e i))^4) := by
    let a := r (e.symm i)
    let b := r i
    let c := r (e i)
    change (b*(a+b+c))^2 ≤ _
    have hSum : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
      nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hSum (sq_nonneg b)).trans
      (by change b^2*(3*(a^2+b^2+c^2)) ≤ (3/2)*(a^4+4*b^4+c^4)
          nlinarith only [sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2)])
  calc
    _ ≤ ∑ i, (3/2:ℝ)*((r (e.symm i))^4+4*(r i)^4+(r (e i))^4) :=
      Finset.sum_le_sum fun i _ ↦ hPoint i
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        Equiv.sum_comp e.symm (fun i ↦ (r i)^4),Equiv.sum_comp e (fun i ↦ (r i)^4)]
      ring

set_option maxHeartbeats 7500000 in
theorem abs_crossoverSourcePositive_tapered_cross_le
    (e : Equiv.Perm J) (H : J → Mˣ) (T : M) (a : ℂ) (ha : ‖a‖ ≤ 1) (r w : J → ℝ)
    (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hr : ∀ j, 0 ≤ r j)
    (hGood : ∀ j, (0 < w j ∨ 0 < w (e j)) → r j ≤ 1/20 ∧
      ‖(g e H j:M)-1‖ ≤ r j ∧ ‖((g e H j)⁻¹:Mˣ).val-1‖ ≤ r j) :
    let F := G ∘ H
    let A := S e F
    let X := crossoverSourcePositiveSiteCost e H T
    |2*(a*∑ i, (w i:ℂ)*(Tᴴ*(F i*(A i)⁻¹-1)).trace).re| ≤
      (∑ i, w i*X i)/2 + 12*K^2*((∑ i, (r i)^4)+
        ∑ i, (r i)^2*crossoverSourcePositiveTaperPrice (w i) (w (e i))) := by
  intro F A X
  let Q (i : J) := (Tᴴ*(F i-F (e i))*((w i:ℂ) • (A i)⁻¹-(w (e i):ℂ) • (A (e i))⁻¹)).trace
  let B := ∑ i, (w i:ℂ)*(Tᴴ*(F i*(A i)⁻¹-1)).trace
  let v (i : J) := r (e.symm i)+r i+r (e i)
  let b (i : J) := (r i)^2*crossoverSourcePositiveTaperPrice (w i) (w (e i))
  let m (i : J) := w i*X i
  have hPos (i : J) : (A i).PosDef :=
    frameMassThreePointAverage_posDef e F (fun j ↦ frameMassGram_posDef (H j)) i
  have h : (3:ℂ)*B = ∑ i, Q i := by
    have hEq := congrArg (fun M' : M ↦ (Tᴴ*M').trace)
      (crossover_tapered_threePoint_summationByParts e F w hPos)
    change (Tᴴ*((3:ℂ) • ∑ i,(w i:ℂ) • (F i*(A i)⁻¹-1))).trace =
      (Tᴴ*(∑ i,(F i-F (e i))*((w i:ℂ) • (A i)⁻¹-(w (e i):ℂ) • (A (e i))⁻¹))).trace at hEq
    simpa only [B,Q,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sum,Matrix.trace_sum,
      smul_eq_mul,← Matrix.mul_assoc] using hEq
  have hB : 3*‖B‖ ≤ 3*(∑ i, m i)/4 + 2*K^2*((∑ i, (r i*v i)^2)+∑ i, b i) := by
    calc
      _ = ‖(3:ℂ)*B‖ := by rw [norm_mul]; norm_num
      _ ≤ ∑ i, ‖Q i‖ := h ▸ norm_sum_le _ _
      _ ≤ ∑ i, ((2*m i+m (e i))/4+2*K^2*((r i*v i)^2+b i)) :=
        Finset.sum_le_sum fun i _ ↦ by
          have h := norm_trace_crossoverSourcePositive_tapered_edge e H T r w i hw hr hGood
          simpa only [Q,X,v,b,m,mul_assoc] using h
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,
          Equiv.sum_comp e m,← Finset.mul_sum,Finset.sum_add_distrib]
        ring
  have hq := sum_crossoverSourcePositive_taper_quartic e r
  have hb : 0 ≤ ∑ i, b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _)
    (div_nonneg (sq_nonneg _) ((hw i).1.trans (le_max_left _ _)))
  have hQ : (∑ i, (r i*v i)^2)+∑ i, b i ≤ 9*((∑ i, (r i)^4)+∑ i, b i) := by
    change (∑ i, (r i*(r (e.symm i)+r i+r (e i)))^2)+∑ i, b i ≤ _
    linarith only [hq,hb]
  have hN : |2*(a*B).re| ≤ 2*‖B‖ := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  have hScale := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2*K^2 by positivity)
  have hB' := hB.trans (add_le_add le_rfl hScale)
  change |2*(a*B).re| ≤ (∑ i, m i)/2+12*K^2*((∑ i, (r i)^4)+∑ i, b i)
  linarith only [hN,hB']

end NHBandPoisson
