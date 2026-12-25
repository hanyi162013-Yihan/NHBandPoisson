module

public import NHBandPoisson.CrossoverScalarQuarticExpansion
public import NHBandPoisson.CrossoverFilteredGaussianMoment

/-! After scaling the Gaussian increments by the square root of
the width, fifth-order local errors have a vanishing integral. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace NHBandPoisson

private theorem abs_add_pow_le {x y : ℝ} (k : ℕ) :
    |x+y|^k ≤ (2:ℝ)^k*(|x|^k+|y|^k) := by
  have h := abs_add_le x y
  rcases le_total |x| |y| with hxy|hyx
  · have h' : |x+y|≤2*|y| := by linarith only [h,hxy]
    exact (pow_le_pow_left₀ (abs_nonneg _) h' _).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg (abs_nonneg x) _)) (by positivity))
  · have h' : |x+y|≤2*|x| := by linarith only [h,hyx]
    exact (pow_le_pow_left₀ (abs_nonneg _) h' _).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg y) _)) (by positivity))

theorem integral_abs_pow_crossoverScaledFilteredInnovation_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) (i : I) {k : ℕ} (hk : 1≤k)
    (s t : ℝ) :
    let f (x : I → ℝ) := |s*crossoverFilteredInnovation e S w x i+t|^k
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    Integrable f μ ∧ (∫ x, f x ∂μ)≤(2:ℝ)^k*
      (|s|^k*(∑ j ∈ S, |w j|)^k*crossoverStdGaussianAbsMoment k+|t|^k) := by
  intro f μ
  let X (x : I → ℝ) := crossoverFilteredInnovation e S w x i
  let g (x : I → ℝ) := (2:ℝ)^k*(|s|^k*|X x|^k+|t|^k)
  obtain ⟨hI,hBound⟩ := integral_abs_pow_crossoverFilteredInnovation_le e S w i hk
  have hX : Measurable X :=
    Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply _).const_mul _
  have hf : Measurable f := ((continuous_abs.pow k).measurable.comp ((hX.const_mul _).add_const _))
  have hB (x : I → ℝ) : f x≤g x := by
    simpa only [f,g,abs_mul,mul_pow] using abs_add_pow_le (x := s*X x) (y := t) k
  have hg : Integrable g μ := ((hI.const_mul _).add (integrable_const _)).const_mul _
  have hf' : Integrable f μ := hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hB x)
  refine ⟨hf',(integral_mono hf' hg hB).trans ?_⟩
  have hSum : (∫ x, |s|^k*|X x|^k+|t|^k ∂μ) =
      (∫ x, |s|^k*|X x|^k ∂μ)+(∫ _ : I → ℝ, |t|^k ∂μ) :=
    integral_add (hI.const_mul _) (integrable_const _)
  unfold g
  rw [integral_const_mul,hSum,integral_const_mul,integral_const,probReal_univ,one_smul]
  have hScaled := mul_le_mul_of_nonneg_left hBound (pow_nonneg (abs_nonneg s) k)
  rw [← mul_assoc] at hScaled
  exact mul_le_mul_of_nonneg_left (add_le_add hScaled le_rfl) (by positivity)

def crossoverRegularScalarRemainderWeight (R : ℝ → ℝ → ℝ) (p x : ℝ) : ℝ :=
  if |p|≤1/4 ∧ |x|≤1/4 then R p x else 0

theorem integral_crossoverRegularScalarRemainderWeight_le {I : Type*} [Fintype I]
    (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ)
    (R : ℝ → ℝ → ℝ) (hR : Measurable (fun p : ℝ × ℝ ↦ R p.1 p.2))
    (hR₀ : ∀ p x, 0≤R p x) (C : ℝ) (hC : 0≤C)
    (hLocal : ∀ p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r → R p x≤C*r^5) :
    let X (x : I → ℝ) (i : I) := s*crossoverFilteredInnovation e S w x i+t
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let M := (2:ℝ)^5*(|s|^5*(∑ j ∈ S, |w j|)^5*crossoverStdGaussianAbsMoment 5+|t|^5)
    (∫ x : I → ℝ, ∑ i, crossoverRegularScalarRemainderWeight R (X x (e i)) (X x i) ∂μ) ≤
      (Fintype.card I:ℝ)*(2*C*M) := by
  intro X μ M
  let G (i : I) (x : I → ℝ) := crossoverRegularScalarRemainderWeight R (X x (e i)) (X x i)
  let H (i : I) (x : I → ℝ) := C*(|X x (e i)|^5+|X x i|^5)
  have hX (i : I) : Measurable (fun x : I → ℝ ↦ X x i) := by
    unfold X crossoverFilteredInnovation
    have hMeas (j : ℕ) : Measurable (fun x : I → ℝ ↦ w j*x ((e^j) i)) := by
      have hEval : Measurable (fun x : I → ℝ ↦ x ((e^j) i)) := measurable_pi_apply _
      exact measurable_const.mul hEval
    exact ((Finset.measurable_fun_sum S fun j _ ↦ hMeas j).const_mul s).add_const t
  have hGM (i : I) : Measurable (G i) := by
    have hp : MeasurableSet {x : I → ℝ | |X x (e i)| ≤ 1/4} :=
      measurableSet_le (continuous_abs.measurable.comp (hX (e i))) measurable_const
    have hx : MeasurableSet {x : I → ℝ | |X x i| ≤ 1/4} :=
      measurableSet_le (continuous_abs.measurable.comp (hX i)) measurable_const
    let U := {x : I → ℝ | |X x (e i)| ≤ 1/4} ∩ {x : I → ℝ | |X x i| ≤ 1/4}
    have hEq : G i = U.indicator (fun x ↦ R (X x (e i)) (X x i)) := by
      funext x
      unfold G crossoverRegularScalarRemainderWeight
      by_cases h : |X x (e i)|≤1/4 ∧ |X x i|≤1/4
      · rw [Set.indicator_of_mem (show x ∈ U from h),ite_eq_left h]
      · rw [Set.indicator_of_notMem (show x ∉ U from h),ite_eq_right h]
    rw [hEq]
    exact ((hR.comp ((hX (e i)).prodMk (hX i))).indicator (hp.inter hx))
  have hG (i : I) (x : I → ℝ) : 0≤G i x ∧ G i x≤H i x := by
    unfold G crossoverRegularScalarRemainderWeight
    split_ifs with h
    · let P := |X x (e i)|
      let Q := |X x i|
      have hM : max P Q≤1/4 := max_le h.1 h.2
      have hM₀ : 0≤max P Q := (abs_nonneg _).trans (le_max_left _ _)
      refine ⟨hR₀ _ _,(hLocal _ _ _ hM₀ hM (le_max_left _ _) (le_max_right _ _)).trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hC
      rcases le_total P Q with hPQ | hQP
      · rw [max_eq_right hPQ]
        exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
      · rw [max_eq_left hQP]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    · exact ⟨le_rfl,by unfold H; positivity⟩
  have hMoment (i : I) : Integrable (fun x : I → ℝ ↦ |X x i|^5) μ ∧
      (∫ x : I → ℝ, |X x i|^5 ∂μ)≤M :=
    integral_abs_pow_crossoverScaledFilteredInnovation_le e S w i (by decide) s t
  have hHI (i : I) : Integrable (H i) μ :=
    (((hMoment (e i)).1.add (hMoment i).1).const_mul C)
  have hGI (i : I) : Integrable (G i) μ :=
    (hHI i).mono' (hGM i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_of_nonneg (hG i x).1] using (hG i x).2)
  change (∫ x : I → ℝ, ∑ i, G i x ∂μ) ≤ _
  rw [integral_finsetSum _ (fun i _ ↦ hGI i)]
  calc
    _ ≤ ∑ _ : I, 2*C*M := by
      apply Finset.sum_le_sum
      intro i _
      refine (integral_mono (hGI i) (hHI i) (fun x ↦ (hG i x).2)).trans ?_
      unfold H
      rw [integral_const_mul,integral_add (hMoment (e i)).1 (hMoment i).1]
      exact (mul_le_mul_of_nonneg_left (add_le_add (hMoment (e i)).2 (hMoment i).2) hC).trans_eq
        (by ring)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end NHBandPoisson
