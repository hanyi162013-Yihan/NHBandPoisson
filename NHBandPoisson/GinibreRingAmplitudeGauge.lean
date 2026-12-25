module

public import NHBandPoisson.GinibreRingFrameEdgeOperator
public import NHBandPoisson.GinibreRingRadialReplacement
public import NHBandPoisson.GinibreProjectedFlagInvariance

/-! The sitewise unitary alignment changes only the amplitude basis.
Equal site Grams give the exact same conditional determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix I F ℂ

private theorem ginibreRingSpatialFrameDiagonal_commute_siteScalar (A : J → M) (w : J → ℂ) :
    Commute (ginibreRingSpatialFrameDiagonal A) (Matrix.diagonal fun p : I ↦ w p.1) := by
  show _ * _ = _ * _
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,ginibreRingSpatialFrameDiagonal,
    Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap,Matrix.blockDiagonal_apply']
  by_cases h : i=j
  · simp [h,mul_comm]
  · simp [h]

theorem exists_ginibreRingAmplitudeGauge_of_site_grams (V₁ V₂ : V)
    (hInv : ∀ i, IsUnit (ginibreRingBlockRows V₁ i).det)
    (hG : ∀ i, (ginibreRingBlockRows V₁ i)ᴴ*ginibreRingBlockRows V₁ i=
      (ginibreRingBlockRows V₂ i)ᴴ*ginibreRingBlockRows V₂ i) :
    ∃ U : ComplexUnitary I, U.val*V₁=V₂ ∧
      (∀ i, U.val*ginibreRingAmplitudeBlock i*U.valᴴ=ginibreRingAmplitudeBlock i) ∧
      (∀ i, U.val*ginibreRingAmplitudeActive i*U.valᴴ=ginibreRingAmplitudeActive i) := by
  let X (i : J) := ginibreRingBlockRows V₁ i
  let Y (i : J) := ginibreRingBlockRows V₂ i
  let B (i : J) := Y i*(X i)⁻¹
  have hB (i : J) : (B i)ᴴ*B i=1 := by
    have hG' : (Y i)ᴴ*Y i=(X i)ᴴ*X i := (hG i).symm
    have hX : (X i)⁻¹ᴴ*(X i)ᴴ=1 := by
      rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ (hInv i),Matrix.conjTranspose_one]
    calc
      _ = (X i)⁻¹ᴴ*((Y i)ᴴ*Y i)*(X i)⁻¹ := by
        simp only [B,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = ((X i)⁻¹ᴴ*(X i)ᴴ)*(X i*(X i)⁻¹) := by
        rw [hG']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX,Matrix.mul_nonsing_inv _ (hInv i),Matrix.mul_one]
  let A := ginibreRingSpatialFrameDiagonal B
  have hA : Aᴴ*A=1 := by
    rw [ginibreRingSpatialFrameDiagonal_adjoint,ginibreRingSpatialFrameDiagonal_mul]
    simp only [hB,ginibreRingSpatialFrameDiagonal_one]
  let U : ComplexUnitary I := ⟨A,Matrix.mem_unitaryGroup_iff'.mpr hA⟩
  have hU : A*Aᴴ=1 := Unitary.mul_star_self_of_mem U.property
  have hRows (i : J) : ginibreRingBlockRows (A*V₁) i=ginibreRingBlockRows V₂ i := by
    rw [ginibreRingSpatialFrameDiagonal_rows_mul]
    change Y i*(X i)⁻¹*X i=Y i
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (hInv i),Matrix.mul_one]
  have hFrame : A*V₁=V₂ := by
    ext ⟨i,a⟩ b
    exact congrArg (fun C : M ↦ C a b) (hRows i)
  have hDiag (w : J → ℂ) :
      A*(Matrix.diagonal fun p : I ↦ w p.1)*Aᴴ=Matrix.diagonal fun p : I ↦ w p.1 := by
    rw [(ginibreRingSpatialFrameDiagonal_commute_siteScalar B w).eq,Matrix.mul_assoc,hU,Matrix.mul_one]
  exact ⟨U,hFrame,fun i ↦ hDiag (fun j ↦ if j=i then 1 else 0),
    fun i ↦ hDiag (ginibreRingOrdinaryWeight i)⟩

theorem ginibreRingSpecialRadialFactor_amplitude_gauge
    (G : ComplexUnitary I) (hE : ∀ i : J, G.val*ginibreRingAmplitudeBlock i*G.valᴴ=ginibreRingAmplitudeBlock i)
    (hΛ : ∀ i : J, G.val*ginibreRingAmplitudeActive i*G.valᴴ=ginibreRingAmplitudeActive i)
    (z : F → ℂ) (A : M) (Q : V) (U : Matrix I (Fin (k*l)) ℂ)
    (X : J → M) (Y : J → ComplexUnitary F) :
    ginibreRingSpecialRadialFactor z A (G.val*Q) (G.val*U) X Y=
      ginibreRingSpecialRadialFactor z A Q U X Y := by
  have hD := ginibreProjectedFlagMean_ambientUnitary G
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q U A
  have hC (i : J) := flagComplementCovariance_ambientUnitary G (ginibreRingAmplitudeActive i) Q U
  simp only [hE,hΛ] at hD hC
  have hB (i : J) :
      (G.val*U)ᴴ*ginibreRingAmplitudeBlock i*(G.val*U)=Uᴴ*ginibreRingAmplitudeBlock i*U := by
    conv_lhs => rw [← hE i]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hg : G.valᴴ*G.val=1 := Unitary.star_mul_self_of_mem G.property
    rw [← Matrix.mul_assoc G.valᴴ G.val, hg,Matrix.one_mul,
      ← Matrix.mul_assoc G.valᴴ G.val,hg,Matrix.one_mul]
  simp only [ginibreRingSpecialRadialFactor,hD,hB,hC]

end NHBandPoisson
