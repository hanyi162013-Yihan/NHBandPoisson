module

public import NHBandPoisson.CrossoverScalarActionFifthMoment
public import NHBandPoisson.CrossoverPinnedScalarQuarticGaussian

/-! The integrated fifth-order remainders vanish at fixed
aspect ratio, also after the fixed-winding angular shift. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson

theorem tendsto_crossoverFilteredFifthRemainder
    (L : ℕ → ℕ) (W t : ℕ → ℝ) (w : ℕ → ℕ → ℝ) {A B D C : ℝ}
    (hW : Tendsto W atTop atTop) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hC : 0≤C)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n)
    (hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B)
    (hShift : ∀ᶠ n in atTop, |t n|≤D/Real.sqrt (W n))
    (R : ℕ → ℝ → ℝ → ℝ) (hR : ∀ n, Measurable (fun p : ℝ × ℝ ↦ R n p.1 p.2))
    (hR₀ : ∀ n p x, 0≤R n p x)
    (hLocal : ∀ n p x r, 0≤r → r≤1/4 → |p|≤r → |x|≤r → R n p x≤C*r^5) :
    let e (n : ℕ) := (finRotate (L n)).symm
    let X (n : ℕ) (x : Fin (L n) → ℝ) (i : Fin (L n)) :=
      (Real.sqrt (W n))⁻¹*crossoverFilteredInnovation (e n) (Finset.range (L n)) (w n) x i+t n
    Tendsto (fun n ↦ W n*(∫ x : Fin (L n) → ℝ, ∑ i,
      crossoverRegularScalarRemainderWeight (R n) (X n x (e n i)) (X n x i)
        ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1))) atTop (𝓝 0) := by
  intro e X
  let m := crossoverStdGaussianAbsMoment 5
  let K := 32*(B^5*m+D^5)
  have hm : 0≤m := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
  have hK : 0≤K := by unfold K; positivity
  have hUpper := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hW)).const_mul (A*(2*C*K)))
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [hW.eventually_ge_atTop 0] with n hn
    refine mul_nonneg hn (integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    unfold crossoverRegularScalarRemainderWeight
    split_ifs
    · exact hR₀ _ _ _
    · exact le_rfl
  · filter_upwards [hW.eventually_gt_atTop 0,hAspect,hWts,hShift] with n hWn hL hWts' hShift'
    let z := Real.sqrt (W n)
    let s := z⁻¹
    let P := ∑ j ∈ Finset.range (L n), |w n j|
    let M := (2:ℝ)^5*(|s|^5*P^5*m+|t n|^5)
    have hz : 0<z := Real.sqrt_pos.mpr hWn
    have hP : 0≤P := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hM : M ≤ K/z^5 := by
      have h₀ := pow_le_pow_left₀ (abs_nonneg (t n)) hShift' 5
      have h₁ : |s|^5*P^5*m ≤ |s|^5*B^5*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hP hWts' _) (pow_nonneg (abs_nonneg s) _)) hm
      change |t n|^5 ≤ (D/z)^5 at h₀
      unfold M
      refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) (by norm_num)).trans_eq ?_
      unfold s K
      rw [abs_of_nonneg (inv_nonneg.mpr hz.le),div_pow,inv_pow]
      field_simp [hz.ne']
      ring
    have hInt := integral_crossoverRegularScalarRemainderWeight_le (e n) (Finset.range (L n))
      (w n) s (t n) (R n) (hR n) (hR₀ n) C hC (hLocal n)
    simp only [Fintype.card_fin] at hInt
    have hI : (∫ x : Fin (L n) → ℝ, ∑ i, crossoverRegularScalarRemainderWeight
        (R n) (X n x (e n i)) (X n x i)
          ∂Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)) ≤ (L n:ℝ)*(2*C*M) := hInt
    refine (mul_le_mul_of_nonneg_left hI hWn.le).trans ?_
    calc
      _ ≤ W n*((L n:ℝ)*(2*C*(K/z^5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM (by positivity)) (Nat.cast_nonneg _)) hWn.le
      _ ≤ W n*((A*W n)*(2*C*(K/z^5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) hWn.le
      _ = A*(2*C*K)*z⁻¹ := by
        have he : z^2=W n := Real.sq_sqrt hWn.le
        rw [← he]
        field_simp [hz.ne']

end NHBandPoisson
