module

public import NHBandPoisson.CrossoverArcCausalTraceFormula
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The ordered Volterra terms have the factorial bound needed for
termwise integration of the short-arc expansion. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]

def crossoverArcVolterraWord (C : ℝ→A) : ℕ→ℝ→A
  | 0 => fun _ ↦ 1
  | n+1 => fun t ↦ ∫ s in (0:ℝ)..t, C s*crossoverArcVolterraWord C n s

omit [CompleteSpace A] in
theorem continuous_crossoverArcVolterraWord_of_intervalIntegrable (C : ℝ→A)
    (hC : ∀ t, IntervalIntegrable C volume 0 t) :
    ∀ n, Continuous (crossoverArcVolterraWord C n)
  | 0 => continuous_const
  | n+1 => by
    have hI (t : ℝ) :
        IntervalIntegrable (fun x ↦ C x*crossoverArcVolterraWord C n x) volume 0 t :=
      (hC t).mul_continuousOn
        (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC n).continuousOn
    exact intervalIntegral.continuous_primitive (fun a b ↦ (hI a).symm.trans (hI b)) 0

omit [CompleteSpace A] in
theorem continuous_crossoverArcVolterraWord (C : ℝ→A) (hC : Continuous C) :
    ∀ n, Continuous (crossoverArcVolterraWord C n) :=
  continuous_crossoverArcVolterraWord_of_intervalIntegrable C (hC.intervalIntegrable 0)

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraIntegral_le_factorial_of_integrable (C F : ℝ→A) (n : ℕ)
    {M D : ℝ} (hM : 0≤M)
    (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hFn : ∀ s∈Icc 0 1, ‖F s‖≤D*((M*s)^n/(n.factorial:ℝ)))
    {t : ℝ} (ht : t∈Icc 0 1) (hI : IntervalIntegrable (fun s ↦ C s*F s) volume 0 t) :
    ‖∫ s in (0:ℝ)..t, C s*F s‖≤D*((M*t)^(n+1)/((n+1).factorial:ℝ)) := by
  let K := M*D*M^n/(n.factorial:ℝ)
  have hSub : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
  have hPoint (s : ℝ) (hs : s∈Icc 0 t) : ‖C s*F s‖≤K*s^n := by
    have hU := mul_le_mul (hCn s (hSub hs)) (hFn s (hSub hs)) (norm_nonneg _) hM
    refine (norm_mul_le _ _).trans (hU.trans_eq ?_)
    unfold K
    rw [mul_pow]
    ring
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  calc
    _ ≤ ∫ s in (0:ℝ)..t, K*s^n :=
      intervalIntegral.integral_mono_on ht.1 hI.norm
        ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 t) hPoint
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ M]
      unfold K
      field_simp
      push_cast
      ring

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraIntegral_le_factorial (C F : ℝ→A) (n : ℕ)
    (hC : ContinuousOn C (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    {M D : ℝ} (hM : 0≤M)
    (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hFn : ∀ s∈Icc 0 1, ‖F s‖≤D*((M*s)^n/(n.factorial:ℝ)))
    {t : ℝ} (ht : t∈Icc 0 1) :
    ‖∫ s in (0:ℝ)..t, C s*F s‖≤D*((M*t)^(n+1)/((n+1).factorial:ℝ)) :=
  norm_crossoverArcVolterraIntegral_le_factorial_of_integrable C F n hM hCn hFn ht
    (((hC.mul hF).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraWord_le_of_intervalIntegrable [NormOneClass A]
    (C : ℝ→A) (hC : ∀ t, IntervalIntegrable C volume 0 t)
    {M : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M) :
    ∀ n, ∀ t∈Icc 0 1, ‖crossoverArcVolterraWord C n t‖≤(M*t)^n/(n.factorial:ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp [crossoverArcVolterraWord]
  | succ n ih =>
    intro t ht
    have h := norm_crossoverArcVolterraIntegral_le_factorial_of_integrable
      C (crossoverArcVolterraWord C n) n hM hCn (D:=1)
      (fun s hs ↦ by simpa only [one_mul] using ih s hs) ht
      ((hC t).mul_continuousOn
        (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC n).continuousOn)
    simpa only [crossoverArcVolterraWord, one_mul] using h

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraWord_le [NormOneClass A] (C : ℝ→A) (hC : Continuous C)
    {M : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M) :
    ∀ n, ∀ t∈Icc 0 1, ‖crossoverArcVolterraWord C n t‖≤(M*t)^n/(n.factorial:ℝ) :=
  norm_crossoverArcVolterraWord_le_of_intervalIntegrable C (hC.intervalIntegrable 0) hM hCn

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraPartialSum_sub_le_of_intervalIntegrable
    (C Φ : ℝ→A) (hC : ∀ t, IntervalIntegrable C volume 0 t)
    (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+(∫ s in (0:ℝ)..t, C s*Φ s))
    {M D : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) :
    ∀ n, ∀ t∈Icc 0 1,
      ‖Φ t-(∑ j ∈ Finset.range n, crossoverArcVolterraWord C j t)‖≤
        D*((M*t)^n/(n.factorial:ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.factorial_zero, Nat.cast_one,
      pow_zero, div_one, mul_one] using hΦn t ht
  | succ n ih =>
    intro t ht
    let V := crossoverArcVolterraWord C
    let F (t : ℝ) := Φ t-(∑ j ∈ Finset.range n, V j t)
    have hF : ContinuousOn F (Icc 0 1) := hΦ.sub
      (continuousOn_finsetSum _ fun j _ ↦
        (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC j).continuousOn)
    have hSub : Icc (0:ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    have hI : IntervalIntegrable (fun s ↦ C s*Φ s) volume 0 t := by
      apply (hC t).mul_continuousOn
      rw [uIcc_of_le ht.1]
      exact hΦ.mono hSub
    have hCW (j : ℕ) : IntervalIntegrable (fun s ↦ C s*V j s) volume 0 t :=
      (hC t).mul_continuousOn
        (continuous_crossoverArcVolterraWord_of_intervalIntegrable C hC j).continuousOn
    have hSum : IntervalIntegrable (fun s ↦ ∑ j ∈ Finset.range n, C s*V j s) volume 0 t :=
      by
        have hEq : (fun s ↦ ∑ j ∈ Finset.range n, C s*V j s) =
            (∑ j ∈ Finset.range n, fun s ↦ C s*V j s) := by
          funext s
          rw [Finset.sum_apply]
        rw [hEq]
        exact IntervalIntegrable.sum (Finset.range n) (fun j _ ↦ hCW j)
    have hEq : Φ t-(∑ j ∈ Finset.range (n+1), V j t) =
        ∫ s in (0:ℝ)..t, C s*F s := by
      have hTerm (j : ℕ) : (∫ s in (0:ℝ)..t, C s*V j s)=V (j+1) t := rfl
      simp only [F, mul_sub, Finset.mul_sum]
      rw [intervalIntegral.integral_sub hI hSum, intervalIntegral.integral_finsetSum
        (s:=Finset.range n) (f:=fun j s ↦ C s*V j s) (fun j _ ↦ hCW j)]
      simp only [hTerm, Finset.sum_range_succ']
      change Φ t-((∑ j ∈ Finset.range n, V (j+1) t)+1)=_
      rw [hSolve t ht]
      abel
    rw [hEq]
    apply norm_crossoverArcVolterraIntegral_le_factorial_of_integrable C F n hM hCn ih ht
    apply (hC t).mul_continuousOn
    rw [uIcc_of_le ht.1]
    exact hF.mono hSub

omit [CompleteSpace A] in
theorem norm_crossoverArcVolterraPartialSum_sub_le (C Φ : ℝ→A) (hC : Continuous C)
    (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+(∫ s in (0:ℝ)..t, C s*Φ s))
    {M D : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) :
    ∀ n, ∀ t∈Icc 0 1,
      ‖Φ t-(∑ j ∈ Finset.range n, crossoverArcVolterraWord C j t)‖≤
        D*((M*t)^n/(n.factorial:ℝ)) :=
  norm_crossoverArcVolterraPartialSum_sub_le_of_intervalIntegrable C Φ
    (hC.intervalIntegrable 0) hΦ hSolve hM hCn hΦn

omit [CompleteSpace A] in
theorem hasSum_crossoverArcVolterraWord_of_integrable_solution [NormOneClass A]
    (C Φ : ℝ→A) (hC : ∀ t, IntervalIntegrable C volume 0 t) (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+(∫ s in (0:ℝ)..t, C s*Φ s))
    {M D : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) {t : ℝ} (ht : t∈Icc 0 1) :
    HasSum (fun n ↦ crossoverArcVolterraWord C n t) (Φ t) := by
  have hSummable := Real.summable_pow_div_factorial (M*t)
  have hNorm : Summable (fun n ↦ ‖crossoverArcVolterraWord C n t‖) :=
    hSummable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦
      norm_crossoverArcVolterraWord_le_of_intervalIntegrable C hC hM hCn n t ht)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hNorm).mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hTop := hSummable.tendsto_atTop_zero.const_mul D
  simp only [mul_zero] at hTop
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hTop
  intro n
  rw [norm_sub_rev]
  exact norm_crossoverArcVolterraPartialSum_sub_le_of_intervalIntegrable C Φ hC hΦ hSolve hM hCn hΦn n t ht

omit [CompleteSpace A] in
theorem hasSum_crossoverArcVolterraWord_of_solution [NormOneClass A]
    (C Φ : ℝ→A) (hC : Continuous C) (hΦ : ContinuousOn Φ (Icc 0 1))
    (hSolve : ∀ t∈Icc 0 1, Φ t=1+(∫ s in (0:ℝ)..t, C s*Φ s))
    {M D : ℝ} (hM : 0≤M) (hCn : ∀ s∈Icc 0 1, ‖C s‖≤M)
    (hΦn : ∀ s∈Icc 0 1, ‖Φ s‖≤D) {t : ℝ} (ht : t∈Icc 0 1) :
    HasSum (fun n ↦ crossoverArcVolterraWord C n t) (Φ t) :=
  hasSum_crossoverArcVolterraWord_of_integrable_solution C Φ (hC.intervalIntegrable 0) hΦ hSolve hM hCn hΦn ht

end NHBandPoisson
