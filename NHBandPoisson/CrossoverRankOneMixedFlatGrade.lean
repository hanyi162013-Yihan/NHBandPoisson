module

public import NHBandPoisson.CrossoverRankOneMixedCanonicalBridge
public import NHBandPoisson.CrossoverGradeSummation

/-! The flat-normalized mixed source polynomial includes the reciprocal
gradient volume. Its coefficients retain the factorial grade bound. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "I" => Fin (l+1) ⊕ Fin (l+1)

def crossoverRankOneFlatSourcePolynomial
    (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (t d₀ : ℂ) (D : Matrix I I ℂ) : ℂ[X] :=
  let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
  Polynomial.C ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/d₀)*
    crossoverRankOneCanonicalSourcePolynomial b y D (crossoverRankOneGaugedCutStaircase x y t)

set_option maxHeartbeats 1500000 in
theorem crossoverRankOneMixedSiteDeterminant_eq_flatSourcePolynomial
    (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (m : ℤ) (hy : (∑ j,y j)=2*Real.pi*(m:ℝ))
    (Q : Matrix (((Fin 1×Fin 1)×Fin l)⊕(Fin 1×Fin 1)) ((Fin 1×Fin 1)×Fin l) ℂ)
    (R : Fin (l+1)→ℂ) (a z d₀ : ℂ) (hd₀ : d₀≠0) :
    let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ j,x j)
    Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup (((Fin 1×Fin 1)×Fin l)⊕(Fin 1×Fin 1)) ℂ →
    let D := crossoverRankOneRegularSiteEdge b y R a
    crossoverRankOneMixedSiteDeterminant b y a z Q R=
      (((l+1:ℕ):ℂ)^2*d₀*
        crossoverNormalBorderSign (((Fin 1×Fin 1)×Fin l)⊕((Fin 1×Fin 1)×Fin l))
          ((Fin 1×Fin 1)⊕(Fin 1×Fin 1)))*
        (crossoverRankOneFlatSourcePolynomial x y (z-a) d₀ D).eval 1 := by
  intro b hQ D
  have h := crossoverRankOneMixedSiteDeterminant_eq_canonicalSourcePolynomial x y m hy Q hQ R a z
  change crossoverRankOneMixedSiteDeterminant b y a z Q R=_ at h
  rw [h]
  unfold crossoverRankOneFlatSourcePolynomial D b
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  field_simp [hd₀]

theorem natDegree_crossoverRankOneFlatSourcePolynomial_le
    (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (t d₀ : ℂ) (D : Matrix I I ℂ) :
    (crossoverRankOneFlatSourcePolynomial x y t d₀ D).natDegree≤2*(l+1)+2 := by
  unfold crossoverRankOneFlatSourcePolynomial crossoverRankOneCanonicalSourcePolynomial
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hCard : Fintype.card I+Fintype.card (Unit ⊕ Unit)=2*(l+1)+2 := by simp [two_mul]
  exact (natDegree_crossoverBorderedSourcePolynomial_le D
    (crossoverRankOneGaugedCutStaircase x y t) _ _).trans_eq hCard

set_option maxHeartbeats 1200000 in
theorem norm_coeff_crossoverRankOneFlatSourcePolynomial_le
    {K C : ℝ} (hK : 0<K) (hC : 0≤C) :
    ∃ A>0, ∀ (l p : ℕ) (x : Fin l→ℝ) (y : Fin (l+1)→ℝ) (t d₀ : ℂ)
      (D : Matrix (Fin (l+1) ⊕ Fin (l+1)) (Fin (l+1) ⊕ Fin (l+1)) ℂ) (hD : IsUnit D.det)
      (hInv : ‖D⁻¹‖≤K)
      (hRow : ∀ i, (∑ j,‖D⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖D⁻¹ i j‖)≤C)
      (Γ : ℝ), ‖D.det/d₀‖≤Real.exp Γ →
      ‖(crossoverRankOneFlatSourcePolynomial x y t d₀ D).coeff p‖≤
        A*Real.exp (Γ+3*ginibreScalarDiagonalIntervalSupport 1 x+
          ginibreScalarDiagonalIntervalSupport p x)*
          (((4*C)*((l+1:ℕ):ℝ)*‖t‖)^p/(p.factorial:ℝ)) := by
  let τ := (2*K)⁻¹
  let a := 16*C*τ
  let A := 2*(3/2)^2*(1+a)^2/τ^2
  have hτ : 0<τ := inv_pos.mpr (mul_pos two_pos hK)
  have ha : 0≤a := mul_nonneg (mul_nonneg (by norm_num) hC) hτ.le
  have hA : 0<A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro l p x y t d₀ D hD hInv hRow hCol Γ hRatio
  let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i,x i)
  let J := crossoverRankOnePhysicalReciprocalJacobian b
  let M := ginibreScalarDiagonalIntervalSupport 1 x
  let Mₚ := ginibreScalarDiagonalIntervalSupport p x
  let F := 1+a*Real.exp M
  let H := (((4*C)*((l+1:ℕ):ℝ)*‖t‖)^p/(p.factorial:ℝ))
  have hJ₀ : 0≤J := crossoverRankOnePhysicalReciprocalJacobian_nonneg b
  have hJ : J≤Real.exp M := (crossoverRankOnePhysicalNormals_le_exp_support x 0).2.2
  have hM : 0≤M := (abs_nonneg _).trans (abs_crossoverCutHeight_sub_le x 0 0)
  have hF : F≤(1+a)*Real.exp M := by
    have h := Real.one_le_exp hM
    unfold F
    rw [add_mul,one_mul]
    exact add_le_add h le_rfl
  have hF₂ : F^2≤(1+a)^2*Real.exp M^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by unfold F; positivity) hF 2
  have hG := norm_coeff_crossoverRankOneCanonicalSourcePolynomial_le (p:=p) x y t D hD
    hK hC hInv hRow hCol
  change ‖(crossoverRankOneCanonicalSourcePolynomial b y D
    (crossoverRankOneGaugedCutStaircase x y t)).coeff p‖≤
      (2*(3/2)^2*‖D.det‖)*(F^2*Real.exp Mₚ)*H/τ^2 at hG
  unfold crossoverRankOneFlatSourcePolynomial
  rw [Polynomial.coeff_C_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hJ₀]
  calc
    _ ≤ J/‖d₀‖*((2*(3/2)^2*‖D.det‖)*(F^2*Real.exp Mₚ)*H/τ^2) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (2*(3/2)^2/τ^2)*(‖D.det/d₀‖*J*F^2)*Real.exp Mₚ*H := by
      rw [norm_div]
      ring
    _ ≤ (2*(3/2)^2/τ^2)*(Real.exp Γ*Real.exp M*((1+a)^2*Real.exp M^2))*Real.exp Mₚ*H := by
      gcongr
    _ = _ := by
      change _ = A*Real.exp (Γ+3*M+Mₚ)*H
      unfold A
      rw [Real.exp_add,Real.exp_add,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      ring

end NHBandPoisson
