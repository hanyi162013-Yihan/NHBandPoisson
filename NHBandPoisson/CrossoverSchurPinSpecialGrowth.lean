module

public import NHBandPoisson.CrossoverSchurPinDeterminantGrowth
public import NHBandPoisson.SchurFlagRingSpecialBound

/-! In the actual radial pencil, a shift of the flag source acts in two
adjoint diagonal blocks. Its Hilbert–Schmidt energy is the compressed
regression energy times twice the number of flavors. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "T" => Fin (k*l)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "S" => GinibreDualityFlavorIndex (k*l) k

def crossoverSchurPinSpecialMatrix (z : F → ℂ) (A : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F) : Matrix S S ℂ :=
  ginibreFormalSpecialMatrix (RingHom.id ℂ)
    (ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A) z
    (fun i ↦ Uᴴ*ginibreRingAmplitudeBlock i*U)
    (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U)
    (fun i ↦ X i*(Y i).val) (fun i ↦ (Y i).valᴴ)

def crossoverSchurPinSourceBlock {ι : Type*} [Fintype ι] (k : ℕ) (D : Matrix ι ι ℂ) :=
  Matrix.blockDiagonal (fun _ : Fin k ↦ D)

theorem crossoverSchurPinSourceBlock_sq {ι : Type*} [Fintype ι] (k : ℕ) (D : Matrix ι ι ℂ) :
    ginibreComplexFrobeniusSq (crossoverSchurPinSourceBlock k D) = k*ginibreComplexFrobeniusSq D := by
  classical
  have he (a b : Fin k) (t : ℂ) : ‖if a=b then t else 0‖^2 = (if a=b then ‖t‖^2 else 0) := by
    by_cases h : a=b <;> simp [h]
  simp [crossoverSchurPinSourceBlock,ginibreComplexFrobeniusSq,Fintype.sum_prod_type,Matrix.blockDiagonal,he,Finset.mul_sum]

def crossoverSchurPinDirection (D : Matrix T T ℂ) (u : ℂ) : Matrix S S ℂ :=
  Matrix.fromBlocks (crossoverSchurPinSourceBlock k (-(u • D))) 0 0 (crossoverSchurPinSourceBlock k (-(u • D)ᴴ))

theorem crossoverSchurPinDirection_sq (D : Matrix T T ℂ) (u : ℂ) :
    ginibreComplexFrobeniusSq (crossoverSchurPinDirection D u) = (2*(k:ℝ))*‖u‖^2*ginibreComplexFrobeniusSq D := by
  have hb {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) :
      ginibreComplexFrobeniusSq (Matrix.fromBlocks A 0 0 B) =
        ginibreComplexFrobeniusSq A+ginibreComplexFrobeniusSq B := by
    simp [ginibreComplexFrobeniusSq,Fintype.sum_sum_type]
  have hn {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
      ginibreComplexFrobeniusSq (-A) = ginibreComplexFrobeniusSq A := by simp [ginibreComplexFrobeniusSq]
  have hs : ginibreComplexFrobeniusSq (u • D) = ‖u‖^2*ginibreComplexFrobeniusSq D := by
    simp [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [crossoverSchurPinDirection,hb,crossoverSchurPinSourceBlock_sq,crossoverSchurPinSourceBlock_sq,hn,hn,ginibreComplexFrobeniusSq_adj,hs]
  ring

theorem crossoverSchurPinSpecialMatrix_source_add (z : F → ℂ) (A H : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F) (u : ℂ) :
    let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
    crossoverSchurPinSpecialMatrix z (A+u • H) Q U X Y =
      crossoverSchurPinSpecialMatrix z A Q U X Y + crossoverSchurPinDirection D u := by
  intro D
  let proj := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U
  have hProj : proj (A+u • H) = proj A + u • proj H := by
    simp only [proj,ginibreProjectedFlagMean,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Finset.sum_add_distrib,← Finset.smul_sum]
  unfold crossoverSchurPinSpecialMatrix
  change ginibreFormalSpecialMatrix _ (proj (A+u • H)) _ _ _ _ _ = _
  rw [hProj]
  ext i j
  rcases i with ⟨i,a⟩|⟨i,a⟩ <;> rcases j with ⟨j,b⟩|⟨j,b⟩ <;> by_cases h : a=b <;>
    simp [ginibreFormalSpecialMatrix,crossoverSchurPinDirection,crossoverSchurPinSourceBlock,D,proj,Matrix.blockDiagonal,
      Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,h] <;> ring

/-- The bound depends on the physical Gaussian cost of a unit pin
direction and the inverse of the central special matrix. There is no
degree-dependent loss for large values of the pin. -/
theorem norm_ginibreRingSpecialRadialFactor_pin_le_preconditioned (z : F → ℂ) (A H : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F)
    (hU : Uᴴ*U=1) (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    (B : Matrix S S ℂ) (hB : IsUnit B.det)
    (hBase : crossoverSchurPinHS (B⁻¹*crossoverSchurPinSpecialMatrix z A Q U X Y) ≤ Real.sqrt (Fintype.card S:ℝ))
    (u : ℂ) :
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    ‖ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y‖ ≤
      ‖B.det‖ * Real.exp ((Real.sqrt (Fintype.card S:ℝ)*‖B⁻¹‖*Real.sqrt ((2*(k:ℝ)/3)*cost))*‖u‖) := by
  intro cost
  let C := crossoverSchurPinSpecialMatrix z A Q U X Y
  let D := ginibreProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U H
  have hD : ginibreComplexFrobeniusSq D ≤ (1/3)*cost := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re]
    exact (trace_re_schurFlagCompressionGram_le U hU (ginibreAmbientFlagMean ginibreRingAmplitudeBlock
      ginibreRingAmplitudeActive Q H)).trans_eq (trace_re_ginibreRingAmbientFlagMean_adjoint_mul Q H hCov)
  have hdir : crossoverSchurPinHS (crossoverSchurPinDirection (k:=k) (l:=l) D u) ≤ ‖u‖*Real.sqrt ((2*(k:ℝ)/3)*cost) := by
    unfold crossoverSchurPinHS
    rw [crossoverSchurPinDirection_sq,← Real.sqrt_sq (norm_nonneg u),← Real.sqrt_mul (sq_nonneg ‖u‖)]
    apply Real.sqrt_le_sqrt
    rw [Real.sq_sqrt (sq_nonneg ‖u‖)]
    nlinarith only [mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity : 0 ≤ 2*(k:ℝ)) (sq_nonneg ‖u‖)),
      Real.sq_sqrt (sq_nonneg ‖u‖)]
  change ‖(crossoverSchurPinSpecialMatrix z (A+u • H) Q U X Y).det‖ ≤ _
  rw [crossoverSchurPinSpecialMatrix_source_add]
  apply (norm_det_add_le_exp_crossoverSchurPinHS_preconditioned B C (crossoverSchurPinDirection D u) hB hBase).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hdir (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_ginibreRingSpecialRadialFactor_pin_le (z : F → ℂ) (A H : M)
    (Q : Matrix I F ℂ) (U : Matrix I T ℂ) (X : J → M) (Y : J → ComplexUnitary F)
    (hU : Uᴴ*U=1) (hCov : ∀ i : J, (flagConstraintCovariance (ginibreRingAmplitudeActive i) Q).PosDef)
    (hInv : IsUnit (crossoverSchurPinSpecialMatrix z A Q U X Y).det) (u : ℂ) :
    let C := crossoverSchurPinSpecialMatrix z A Q U X Y
    let cost := ginibreFlagMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q H
    ‖ginibreRingSpecialRadialFactor z (A+u • H) Q U X Y‖ ≤
      ‖C.det‖ * Real.exp ((Real.sqrt (Fintype.card S:ℝ)*‖C⁻¹‖*Real.sqrt ((2*(k:ℝ)/3)*cost))*‖u‖) := by
  intro C cost
  have hBase : crossoverSchurPinHS (C⁻¹*C) ≤ Real.sqrt (Fintype.card S:ℝ) := by
    rw [Matrix.nonsing_inv_mul _ hInv]
    simp [crossoverSchurPinHS,ginibreComplexFrobeniusSq_eq_trace_re]
  exact norm_ginibreRingSpecialRadialFactor_pin_le_preconditioned z A H Q U X Y hU hCov C hInv hBase u

end NHBandPoisson
