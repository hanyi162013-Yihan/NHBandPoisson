module

public import NHBandPoisson.PhaseProductFourthMoment

/-! The phase multiplier fourth moment for Fourier support in a translate
of a bounded nonnegative cube, as in Lemma 8.1. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

noncomputable def phaseLaurentMonomial {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, phaseAtAngle (x i)^(k i)

noncomputable def phaseProductLaurentPolynomial {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (x : Fin n → ℝ) : ℂ :=
  ∑ r, c r*phaseLaurentMonomial (k r) x

theorem norm_phaseLaurentMonomial {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) :
    ‖phaseLaurentMonomial k x‖=1 := by
  simp [phaseLaurentMonomial,norm_prod,norm_zpow]

theorem phaseProductL2Norm_mul_phaseLaurentMonomial {n : ℕ} (a : Fin n → ℝ)
    (k : Fin n → ℤ) (F : (Fin n → ℝ) → ℂ) :
    phaseProductL2Norm a (fun x ↦ phaseLaurentMonomial k x*F x)=phaseProductL2Norm a F := by
  simp only [phaseProductL2Norm,norm_mul,norm_phaseLaurentMonomial,one_mul]

theorem phaseProductLaurentPolynomial_eq_shift {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ) (hb : ∀ r i, b i≤k r i)
    (x : Fin n → ℝ) :
    phaseProductLaurentPolynomial c k x=
      phaseLaurentMonomial (fun i ↦ b i-1) x*
        phaseProductPolynomial c (fun r i ↦ (k r i-b i+1).toNat) x := by
  unfold phaseProductLaurentPolynomial phaseProductPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_left_comm]
  congr 1
  unfold phaseLaurentMonomial phaseMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hne : phaseAtAngle (x i)≠0 := by
    intro h
    simpa [h] using norm_phaseAtAngle (x i)
  have h₀ : 0≤k r i-b i+1 := by linarith [hb r i]
  rw [← zpow_natCast,← zpow_add₀ hne,Int.toNat_of_nonneg h₀]
  congr 1
  ring

theorem phaseProductL2Norm_laurentPrefixMultiplier_fourth (d : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ)
    (hb : ∀ r i, b i≤k r i ∧ k r i≤b i+d) :
    phaseProductL2Norm a (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductLaurentPolynomial c k x)≤
      (phaseMultiplierConstant (d+2)*phaseMultiplierConstant (d+1))*
        phaseMultiplierWeightedSquare (2*d+5) a v₀ v *
        phaseProductL2Norm a (phaseProductLaurentPolynomial c k) := by
  let e (r : I) (i : Fin n) := (k r i-b i+1).toNat
  let q (i : Fin n) := b i-1
  let P := phaseProductPolynomial c e
  have he (r : I) (i : Fin n) : 0<e r i ∧ e r i≤d+1 := by
    dsimp [e]
    have h₁ := (hb r i).1
    have h₂ := (hb r i).2
    omega
  have hP : phaseProductLaurentPolynomial c k=fun x ↦ phaseLaurentMonomial q x*P x :=
    funext (phaseProductLaurentPolynomial_eq_shift c k b (fun r i ↦ (hb r i).1))
  rw [hP,phaseProductL2Norm_mul_phaseLaurentMonomial]
  have hF :
      (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*(phaseLaurentMonomial q x*P x))=
      (fun x ↦ phaseLaurentMonomial q x*((phasePrefixMultiplier v₀ v x)^2*P x)) := by
    funext x
    ring
  rw [hF,phaseProductL2Norm_mul_phaseLaurentMonomial]
  simpa only [show 2*(d+1)+3=2*d+5 by omega] using
    phaseProductL2Norm_prefixMultiplier_fourth_bound (d+1) a ha v₀ v c e he

end NHBandPoisson
