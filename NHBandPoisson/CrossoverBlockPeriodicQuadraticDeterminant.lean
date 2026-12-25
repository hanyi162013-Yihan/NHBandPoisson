module

public import NHBandPoisson.CrossoverRegularTraceLogSecondOrder
public import NHBandPoisson.GinibrePeriodicDeterminantExpansion

/-! A second-order determinant expansion for nearest-neighbor ring operators,
with arbitrary fixed-dimensional site blocks and an error proportional to the
largest local increment times its total energy. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "q" => (Fintype.card J:ℝ)
local notation "I" => Fin L × J
local notation "M" => Matrix I I ℂ
local notation "band" => ginibreBandedWithin (fun i j : I ↦ cyclicBlockDistance (Prod.fst i) (Prod.fst j)) 1
local notation "HS" => ginibreComplexFrobeniusSq

set_option maxHeartbeats 1500000 in
theorem exists_crossoverBlockPeriodicQuadraticDeterminant (A B C R : M) (hA : IsUnit A.det)
    (v : Fin L → ℝ) {K D ρ : ℝ} (hK : 0≤K) (hD : 0≤D) (hρ : 0≤ρ)
    (hv : ∀ i, 0≤v i ∧ v i≤ρ) (hInv : ‖A⁻¹‖≤K) (hSmall : K*(3*q*D*ρ)≤1/2)
    (hBT : band (B+C+R)) (hB : band B) (hBC : band (C+R)) (hR : band R)
    (hET : ∀ i j, ‖(B+C+R) i j‖≤D*v i.1) (hEB : ∀ i j, ‖B i j‖≤D*v i.1)
    (hEC : ∀ i j, ‖(C+R) i j‖≤D*(v i.1)^2)
    (hER : ∀ i j, ‖R i j‖≤D*(v i.1)^3) :
    ∃ z : ℂ, (A+B+C+R).det=A.det*Complex.exp z ∧
      ‖z-((A⁻¹*(B+C)).trace-((A⁻¹*B)*(A⁻¹*B)).trace/2)‖≤
        (18*q^3*(K*D)^3+3*q^2*(K*D)+4*q^2*(K*D)^2)*ρ*(∑ i, (v i)^2) := by
  let S := ∑ i, (v i)^2
  have hS : 0≤S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hOp : ‖B+C+R‖≤3*q*D*ρ := by
    have h := l2_norm_ginibrePeriodicBand_le _ hBT (mul_nonneg hD hρ)
      (fun i j ↦ (hET i j).trans (mul_le_mul_of_nonneg_left (hv i.1).2 hD))
    simp only [Nat.cast_one] at h
    exact h.trans_eq (by ring)
  let E := A⁻¹*(B+C+R)
  let X := A⁻¹*B
  let Y := A⁻¹*(C+R)
  have hE : ‖E‖≤3*q*(K*D)*ρ := by
    exact ((norm_mul_le _ _).trans (mul_le_mul hInv hOp (norm_nonneg _) hK)).trans_eq (by ring)
  have hHalf : ‖E‖≤1/2 := by
    calc
      _ ≤ 3*q*(K*D)*ρ := hE
      _ = K*(3*q*D*ρ) := by ring
      _ ≤ _ := hSmall
  have hF (N : M) (hBand : band N) {d : ℝ} (hd : 0≤d)
      (hNm : ∀ i j, ‖N i j‖≤d*v i.1) : HS (A⁻¹*N)≤3*q^2*(K*d)^2*S := by
    have hFrob := ginibreComplexFrobeniusSq_periodicBand_le N 1 hBand (fun i ↦ d*v i) hNm
    simp only [Nat.cast_one] at hFrob
    simp only [mul_pow,← Finset.mul_sum] at hFrob
    calc
      _ ≤ ‖A⁻¹‖^2*HS N := ginibreComplexFrobeniusSq_mul_le _ _
      _ ≤ K^2*((2*(1:ℝ)+1)*q^2*(d^2*S)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hInv 2) hFrob (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hFE : HS E≤3*q^2*(K*D)^2*S := hF _ hBT hD hET
  have hFX : HS X≤3*q^2*(K*D)^2*S := hF _ hB hD hEB
  have hFY : HS Y≤3*q^2*(K*(D*ρ))^2*S := by
    apply hF _ hBC (mul_nonneg hD hρ)
    intro i j
    refine (hEC i j).trans ?_
    calc
      D*(v i.1)^2 = (D*v i.1)*v i.1 := by ring
      _ ≤ (D*v i.1)*ρ :=
        mul_le_mul_of_nonneg_left (hv i.1).2 (mul_nonneg hD (hv i.1).1)
      _ = (D*ρ)*v i.1 := by ring
  have hEntry : (∑ j, ∑ i, ‖R i j‖)≤3*q^2*D*ρ*S := by
    have h := sum_norm_ginibrePeriodicBand_le R 1 hR (fun i ↦ (D*ρ)*(v i)^2)
      (fun i ↦ mul_nonneg (mul_nonneg hD hρ) (sq_nonneg _)) (fun i j ↦ by
        refine (hER i j).trans ?_
        calc
          D*(v i.1)^3 = (D*(v i.1)^2)*v i.1 := by ring
          _ ≤ (D*(v i.1)^2)*ρ :=
            mul_le_mul_of_nonneg_left (hv i.1).2 (by positivity)
          _ = (D*ρ)*(v i.1)^2 := by ring)
    simp only [Nat.cast_one,← Finset.mul_sum] at h
    exact h.trans_eq (by change (2*(1:ℝ)+1)*q^2*((D*ρ)*S)=3*q^2*D*ρ*S; ring)
  have hSqrt (N : M) {d : ℝ} (hd : 0≤d) (hN : HS N≤3*q^2*d^2*S) :
      Real.sqrt (HS N)≤(2*q)*d*Real.sqrt S := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (ginibreComplexFrobeniusSq_nonneg _),mul_pow,mul_pow,Real.sq_sqrt hS]
    exact hN.trans (by nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg q) (sq_nonneg d)) hS])
  have hKD : 0≤K*D := mul_nonneg hK hD
  have hSE := hSqrt E hKD hFE
  have hSX := hSqrt X hKD hFX
  have hSY := hSqrt Y (mul_nonneg hK (mul_nonneg hD hρ)) hFY
  obtain ⟨z,hz,hErr⟩ := exists_crossoverRegularDeterminant_split_quadratic_expansion A B C R hA hHalf
  refine ⟨z,hz,hErr.trans ?_⟩
  change 2*‖E‖*HS E+‖A⁻¹‖*(∑ j, ∑ i, ‖R i j‖)+
    Real.sqrt (HS Y)*(Real.sqrt (HS E)+Real.sqrt (HS X))/2≤_
  calc
    _ ≤ 2*(3*q*(K*D)*ρ)*(3*q^2*(K*D)^2*S)+K*(3*q^2*D*ρ*S)+
        ((2*q)*(K*(D*ρ))*Real.sqrt S)*((2*q)*(K*D)*Real.sqrt S+(2*q)*(K*D)*Real.sqrt S)/2 := by
      gcongr
      exact ginibreComplexFrobeniusSq_nonneg _
    _ = _ := by
      calc
        _ = 18*q^3*(K*D)^3*ρ*S+3*q^2*(K*D)*ρ*S+4*q^2*(K*D)^2*ρ*(Real.sqrt S)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hS]; ring

end NHBandPoisson
