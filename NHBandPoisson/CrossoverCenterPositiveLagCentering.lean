module

public import NHBandPoisson.CrossoverCenterHermitianPositiveLag
public import NHBandPoisson.CrossoverSourceGaussianArcLimit
public import NHBandPoisson.CrossoverPinnedScalarQuarticGaussian

/-! Centering a Frobenius mass field removes precisely its constant
mode from the positive determinant contraction. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "L" => ((l+1:ℕ):ℂ)

def crossoverCenterPositiveMassMean (Y : J→M) : M :=
  (L⁻¹:ℂ) • ∑ i : J,Y i

theorem sum_eq_length_smul_crossoverCenterPositiveMassMean (Y : J→M) :
    (∑ i : J,Y i)=L • crossoverCenterPositiveMassMean Y := by
  unfold crossoverCenterPositiveMassMean
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero l)),one_smul]

set_option maxHeartbeats 9500000 in
theorem crossoverCenterHermitianPositiveLagCoefficient_sub_centered (Y : J→M) :
    let U := crossoverCenterPositiveMassMean Y
    crossoverCenterHermitianPositiveLagCoefficient Y-
        crossoverCenterHermitianPositiveLagCoefficient (fun i ↦ Y i-U) =
      ((k+1:ℕ):ℂ)*L*(∑ h : J,crossoverCenterPositiveTraceLogLag h)*(U^2).trace := by
  intro U
  have hMean : (∑ i : J,Y i)=L • U := sum_eq_length_smul_crossoverCenterPositiveMassMean Y
  have hMeanShift (h : J) : (∑ i : J,Y (i+h))=L • U :=
    (Equiv.sum_comp (Equiv.addRight h) Y).trans hMean
  have h (h : J) : (∑ i : J,(Y i*Y (i+h)).trace)-
      (∑ i : J,((Y i-U)*(Y (i+h)-U)).trace)=L*(U^2).trace := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib,
      ← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,hMean,hMeanShift,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Matrix.smul_mul,Matrix.mul_smul,
      ← Nat.cast_smul_eq_nsmul ℂ,Matrix.trace_smul,smul_eq_mul,pow_two]
    ring
  simp only [crossoverCenterHermitianPositiveLagCoefficient,← mul_sub,← Finset.sum_sub_distrib,h,← Finset.sum_mul]
  ring

theorem crossoverSourceFilteredHermitian_pinned_eq_centered (w : ℕ→ℝ) (x : J×(F×F)→ℝ)
    (i : J) :
    let Y := crossoverSourceFilteredHermitian (Finset.range (l+1)) w x
    crossoverSourceFilteredHermitian (Finset.range (l+1)) (crossoverPinnedScalarFilter (l+1) w) x i=
      Y i-crossoverCenterPositiveMassMean Y := by
  intro Y
  let e := (finRotate (l+1)).symm
  let R := Finset.range (l+1)
  let f (j : J) (p : F×F) := crossoverFilteredInnovation e R w (fun j ↦ x (j,p)) j
  let H := crossoverCompactFrobeniusCoordinates (k+1)
  have hMean : crossoverCenterPositiveMassMean Y=
      H (fun p ↦ (∑ j : J,f j p)/((l+1:ℕ):ℝ)) := by
    have hInv : L⁻¹=((((l+1:ℕ):ℝ)⁻¹:ℝ):ℂ) := by simp
    have hF : (fun p ↦ (∑ j : J,f j p)/((l+1:ℕ):ℝ))=
        (((l+1:ℕ):ℝ)⁻¹) • ∑ j : J,f j := by
      funext p
      simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      ring
    rw [hF,map_smul,map_sum]
    change L⁻¹ • (∑ j : J,H (f j))=_
    rw [hInv,← Complex.coe_smul]
  rw [hMean]
  change H _=H (f i)-H _
  rw [← map_sub]
  congr 1
  funext p
  exact crossoverFilteredInnovation_pinned_eq w (fun j ↦ x (j,p)) i

theorem crossoverCenterPositiveMassMean_sourceFiltered (w : ℕ→ℝ)
    (x : J×(F×F)→ℝ) :
    crossoverCenterPositiveMassMean (crossoverSourceFilteredHermitian (Finset.range (l+1)) w x) =
      crossoverCompactFrobeniusCoordinates (k+1) (fun p ↦
        ((∑ j ∈ Finset.range (l+1),w j)/((l+1:ℕ):ℝ))*∑ i : J,x (i,p)) := by
  let H := crossoverCompactFrobeniusCoordinates (k+1)
  let f (i : J) := crossoverFilteredCoordinate (finRotate (l+1)).symm
    (Finset.range (l+1)) w x i
  change L⁻¹ • (∑ i : J,H (f i))=_
  have hQ : L⁻¹ • (∑ i : J,H (f i)) = H (((((l+1:ℕ):ℝ)⁻¹):ℝ) • ∑ i : J,f i) := by
    rw [map_smul,map_sum,← Complex.coe_smul]
    congr 1
    simp
  rw [hQ]
  congr 1
  funext p
  have hSum : (∑ i : J, f i p)=(∑ j ∈ Finset.range (l+1),w j)*∑ i : J,x (i,p) := by
    simp only [f,crossoverFilteredCoordinate,crossoverFilteredInnovation]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum,Equiv.sum_comp ((finRotate (l+1)).symm^j) (fun i ↦ x (i,p))]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [hSum]
  ring

end NHBandPoisson
