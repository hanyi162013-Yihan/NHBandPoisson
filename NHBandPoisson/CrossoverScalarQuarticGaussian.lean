module

public import NHBandPoisson.CrossoverFilteredGaussianPolynomial

/-! The quartic coefficient of the scalar action and its
mean-square concentration under the stationary Gaussian reference. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverScalarActionQuartic (q p x : ℝ) : ℝ :=
  ((5*q-2)/648)*(p^4+x^4) + ((4*q-1)/162)*(p*x^3+p^3*x) +
    ((2*q-1)/108)*p^2*x^2

theorem crossoverScalarActionQuartic_expand (q p x : ℝ) :
    let u := (x-p)/3
    let v := (p^2+x^2)/6
    let w := (x^3-p^3)/18
    let z := (p^4+x^4)/72
    crossoverScalarActionQuartic q p x =
      (1-q)*z+(q-1/2)*(v^2+2*u*w)+(1/3-q)*(3*u^2*v)+(q-1/4)*u^4 := by
  dsimp only
  unfold crossoverScalarActionQuartic
  ring

def crossoverScalarQuarticCoefficients (q : ℝ) : Fin 5 → ℝ :=
  ![(5*q-2)/648, (4*q-1)/162, (2*q-1)/108, (4*q-1)/162, (5*q-2)/648]

def crossoverScalarQuarticLags : Fin 5 → Fin 4 → ℕ :=
  ![![0,0,0,0], ![1,0,0,0], ![1,1,0,0], ![1,1,1,0], ![1,1,1,1]]

theorem sum_abs_crossoverScalarQuarticCoefficients_le {q : ℝ} (hq : 0≤q) (hq₁ : q≤1) :
    (∑ k, |crossoverScalarQuarticCoefficients q k|) ≤ 1 := by
  have h₀ : |(5*q-2)/648| ≤ 3/648 := abs_le.mpr (by constructor <;> linarith only [hq,hq₁])
  have h₁ : |(4*q-1)/162| ≤ 3/162 := abs_le.mpr (by constructor <;> linarith only [hq,hq₁])
  have h₂ : |(2*q-1)/108| ≤ 1/108 := abs_le.mpr (by constructor <;> linarith only [hq,hq₁])
  simp only [crossoverScalarQuarticCoefficients,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ]
  linarith only [h₀,h₁,h₂]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem crossoverScalarActionQuartic_eq_lag_polynomial (e : Equiv.Perm I) (q : ℝ)
    (v : I → ℝ) (i : I) :
    crossoverScalarActionQuartic q (v (e i)) (v i) =
      ∑ k, crossoverScalarQuarticCoefficients q k *
        ∏ j, v ((e^(crossoverScalarQuarticLags k j)) i) := by
  simp only [crossoverScalarQuarticCoefficients,crossoverScalarQuarticLags,Fin.sum_univ_succ,
    Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,
    Matrix.cons_val_zero,Matrix.cons_val_succ,pow_zero,pow_one,Equiv.Perm.one_apply]
  unfold crossoverScalarActionQuartic
  ring

def crossoverScalarQuarticReferenceMean (e : Equiv.Perm I) (T : Finset ℕ)
    (w : ℕ → ℝ) (q : ℝ) (i : I) : ℝ :=
  ∑ k, crossoverScalarQuarticCoefficients q k *
    crossoverFilteredMonomialMean e T w (crossoverScalarQuarticLags k) i

theorem crossoverScalarQuarticGaussianSum_eq_centered (e : Equiv.Perm I)
    (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset I) (q : ℝ) (x : I → ℝ) :
    let f := crossoverFilteredInnovation e T w x
    (∑ i ∈ S, (crossoverScalarActionQuartic q (f (e i)) (f i)-
      crossoverScalarQuarticReferenceMean e T w q i)) =
      ∑ k, crossoverScalarQuarticCoefficients q k*(∑ i ∈ S,
        crossoverCenteredFilteredMonomial e T w (crossoverScalarQuarticLags k) i x) := by
  intro f
  simp_rw [crossoverScalarActionQuartic_eq_lag_polynomial e q]
  unfold crossoverScalarQuarticReferenceMean
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [crossoverCenteredFilteredMonomial_eq_product_sub_mean,f,Finset.mul_sum]

theorem integrable_sq_crossoverScalarQuarticGaussianSum (e : Equiv.Perm I)
    (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset I) (q : ℝ) :
    let f (x : I → ℝ) := crossoverFilteredInnovation e T w x
    Integrable (fun x : I → ℝ ↦ (∑ i ∈ S, (crossoverScalarActionQuartic q (f x (e i)) (f x i)-
      crossoverScalarQuarticReferenceMean e T w q i))^2)
        (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := by
  dsimp only
  simp_rw [crossoverScalarQuarticGaussianSum_eq_centered e T w S q]
  exact integrable_sq_crossoverCenteredFilteredPolynomialSum Finset.univ e T w
    crossoverScalarQuarticLags (crossoverScalarQuarticCoefficients q) S

theorem integral_sq_crossoverScalarQuarticGaussianSum_le (e : Equiv.Perm I)
    (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset I) {q : ℝ} (hq : 0≤q) (hq₁ : q≤1) :
    let f (x : I → ℝ) := crossoverFilteredInnovation e T w x
    (∫ x : I → ℝ, (∑ i ∈ S, (crossoverScalarActionQuartic q (f x (e i)) (f x i) -
      crossoverScalarQuarticReferenceMean e T w q i))^2 ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤
        (S.card:ℝ)*crossoverCyclicMonomialVarianceBound 4*(∑ j ∈ T, |w j|)^8 := by
  intro f
  let c := crossoverScalarQuarticCoefficients q
  let a := crossoverScalarQuarticLags
  have hEq (x : I → ℝ) :
      (∑ i ∈ S, (crossoverScalarActionQuartic q (f x (e i)) (f x i)-
        crossoverScalarQuarticReferenceMean e T w q i)) =
        ∑ k, c k*(∑ i ∈ S, crossoverCenteredFilteredMonomial e T w (a k) i x) :=
    crossoverScalarQuarticGaussianSum_eq_centered e T w S q x
  simp_rw [hEq]
  refine (integral_sq_crossoverCenteredFilteredPolynomialSum_le Finset.univ e T w a c S).trans ?_
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ (S.card:ℝ)*crossoverCyclicMonomialVarianceBound 4*1^2*(∑ j ∈ T, |w j|)^(4*2) := by
      have hc := sum_abs_crossoverScalarQuarticCoefficients_le hq hq₁
      have hV := crossoverCyclicMonomialVarianceBound_nonneg 4
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) hc 2)
          (mul_nonneg (Nat.cast_nonneg _) hV))
        (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)
    _ = _ := by norm_num

/-- For the full scalar innovation filter the quartic average has
mean-square error of order (L/W^2). -/
theorem integral_sq_crossoverScalarARQuarticAverage_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    {n : ℕ} (hn : 0<n) (e : Equiv.Perm (Fin n)) {W : ℝ} (hW : 0<W) :
    let w := crossoverScalarARWeight q n
    let f (x : Fin n → ℝ) := crossoverFilteredInnovation e (Finset.range n) w x
    (∫ x : Fin n → ℝ, ((∑ i, (crossoverScalarActionQuartic q (f x (e i)) (f x i)-
      crossoverScalarQuarticReferenceMean e (Finset.range n) w q i))/W)^2
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      ((n:ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 4*(12/δ^2)^8 := by
  intro w f
  have hWts := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hBulk hn (Nat.zero_le n)
  simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hWts
  have h := integral_sq_crossoverScalarQuarticGaussianSum_le e (Finset.range n) w Finset.univ
    hq (hBulk.trans (sub_le_self _ hδ.le))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  simp_rw [div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sq_nonneg W))).trans ?_
  have hV := crossoverCyclicMonomialVarianceBound_nonneg 4
  calc
    _ ≤ (n:ℝ)*crossoverCyclicMonomialVarianceBound 4*(12/δ^2)^8*(W^2)⁻¹ := by
      gcongr
    _ = _ := by ring

end NHBandPoisson
