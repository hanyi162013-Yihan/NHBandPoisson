module

public import NHBandPoisson.GinibreUnitaryWrapVandermonde
public import NHBandPoisson.GinibreUnitaryHeatSummable
public import NHBandPoisson.GinibreGaussianFourierMoments

/-! The exact phase of the circular Vandermonde matches the phase of
the zero Gaussian lift. The remaining correction is the real sinc product. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

theorem ginibreUnitaryEigenangle_exp_sub_phase (a b : ℝ) :
    Complex.exp (Complex.I*(b:ℂ))-Complex.exp (Complex.I*(a:ℂ)) =
      Complex.I * ginibreGaussianPhase 1 ((a+b)/2) *
        ((b-a:ℝ):ℂ) * (Real.sinc ((b-a)/2):ℂ) := by
  let d := (b-a)/2
  let m := (a+b)/2
  have h1 : Complex.I*(b:ℂ) = Complex.I*(m:ℂ)+(d:ℂ)*Complex.I := by
    dsimp [m,d]; push_cast; ring
  have h2 : Complex.I*(a:ℂ) = Complex.I*(m:ℂ)-((d:ℂ)*Complex.I) := by
    dsimp [m,d]; push_cast; ring
  have hS : Complex.exp ((d:ℂ)*Complex.I)-Complex.exp (-((d:ℂ)*Complex.I)) =
      (2:ℂ)*Complex.I*(Real.sin d:ℂ) := by
    rw [Complex.ofReal_sin,Complex.sin,neg_mul]
    calc
      _ = (-1:ℂ)*(Complex.exp (-((d:ℂ)*Complex.I))-Complex.exp ((d:ℂ)*Complex.I)) := by ring
      _ = Complex.I^2*(Complex.exp (-((d:ℂ)*Complex.I))-Complex.exp ((d:ℂ)*Complex.I)) := by
        rw [Complex.I_sq]
      _ = _ := by ring
  have hD : 2*Real.sin d=(b-a)*Real.sinc d := by
    by_cases hd : d=0
    · have hba : b-a=0 := by dsimp [d] at hd; linarith
      simp [hd,hba]
    · rw [Real.sinc_of_ne_zero hd]
      have he : b-a=2*d := by dsimp [d]; ring
      rw [he]
      field_simp
  rw [h1,h2,sub_eq_add_neg (Complex.I*(m:ℂ)) ((d:ℂ)*Complex.I),
    Complex.exp_add,Complex.exp_add,← mul_sub,hS]
  have hDc := congrArg (fun z : ℝ ↦ (z:ℂ)) hD
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at hDc
  rw [show Complex.exp (Complex.I*(m:ℂ))*((2:ℂ)*Complex.I*(Real.sin d:ℂ)) =
    Complex.I*Complex.exp (Complex.I*(m:ℂ))*((2:ℂ)*(Real.sin d:ℂ)) by ring,hDc]
  simp only [ginibreGaussianPhase,Complex.ofReal_one,mul_one,m,d,mul_assoc]

private theorem sum_ginibreAnglePairs (k : ℕ) (θ : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, if i<j then θ i+θ j else 0) =
      ((k:ℝ)-1)*(∑ i : Fin k,θ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hRow (i : Fin k) :
        (∑ j : Fin (k+1), if i.castSucc<j then θ i.castSucc+θ j else 0) =
          (∑ j : Fin k, if i<j then θ i.castSucc+θ j.castSucc else 0) +
            (θ i.castSucc+θ (Fin.last k)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_castSucc_iff,Fin.castSucc_lt_last,ite_eq_left]
    have hLast : (∑ j : Fin (k+1), if Fin.last k<j then θ (Fin.last k)+θ j else 0)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (not_lt_of_ge (Fin.le_last j))
    rw [Fin.sum_univ_castSucc, hLast, add_zero]
    simp_rw [hRow]
    rw [Finset.sum_add_distrib,ih (fun i ↦ θ i.castSucc),Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Fin.sum_univ_castSucc (f:=θ),Nat.cast_succ]
    ring

theorem sum_ginibreLowerEntryAngles {k : ℕ} (θ : Fin k → ℝ) :
    (∑ p : FlagLowerEntry k, (θ p.1+θ p.2.val)) = ((k:ℝ)-1)*(∑ i : Fin k,θ i) := by
  rw [Fintype.sum_sigma,← sum_ginibreAnglePairs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  change (∑ j : {j : Fin k // i<j}, (θ i+θ j.val)) = _
  exact (Finset.sum_subtype (Finset.univ.filter fun j : Fin k ↦ i<j)
    (p:=fun j ↦ i<j) (fun j ↦ by simp) (fun j ↦ θ i+θ j)).symm

theorem prod_ginibreUnitaryWrapPhase {k : ℕ} (θ : Fin k → ℝ) :
    (∏ p : FlagLowerEntry k, ginibreGaussianPhase 1 ((θ p.1+θ p.2.val)/2)) =
      ∏ i : Fin k, ginibreGaussianPhase (ginibreWeylFrequencyCenter k) (θ i) := by
  simp only [ginibreGaussianPhase,Complex.ofReal_one,mul_one,← Complex.exp_sum]
  congr 1
  have hL : (∑ p : FlagLowerEntry k, Complex.I*(((θ p.1+θ p.2.val)/2:ℝ):ℂ)) =
      Complex.I*((((∑ p : FlagLowerEntry k, (θ p.1+θ p.2.val))/2):ℝ):ℂ) := by
    rw [← Finset.mul_sum,← Complex.ofReal_sum,← Finset.sum_div]
  rw [hL, sum_ginibreLowerEntryAngles, ← Finset.mul_sum, ← Complex.ofReal_sum]
  unfold ginibreWeylFrequencyCenter
  push_cast
  ring

theorem det_ginibreUnitaryEigenangle_vandermonde_phase {k : ℕ} (θ : Fin k → ℝ) :
    (Matrix.vandermonde (fun i ↦ Complex.exp (Complex.I*(θ i:ℂ)))).det =
      ((∏ _ : FlagLowerEntry k, Complex.I) *
        (∏ i : Fin k, ginibreGaussianPhase (ginibreWeylFrequencyCenter k) (θ i))) *
        (Matrix.vandermonde fun i ↦ (θ i:ℂ)).det * (ginibreUnitaryWrapSinc θ:ℂ) := by
  have h (p : FlagLowerEntry k) : Real.sinc ((θ p.2.val-θ p.1)/2) =
      Real.sinc ((θ p.1-θ p.2.val)/2) := by
    rw [show (θ p.2.val-θ p.1)/2 = -((θ p.1-θ p.2.val)/2) by ring,Real.sinc_neg]
  rw [det_ginibreVandermonde_pairs]
  simp_rw [ginibreUnitaryEigenangle_exp_sub_phase,h,Finset.prod_mul_distrib,prod_ginibreUnitaryWrapPhase]
  rw [det_ginibreVandermonde_pairs]
  unfold ginibreUnitaryWrapSinc
  push_cast
  rfl

end NHBandPoisson
