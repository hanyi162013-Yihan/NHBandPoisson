module

public import NHBandPoisson.GinibreSpecialCompressionFactor
public import NHBandPoisson.GinibreCutVolterra

/-! The residual grade parameter passes through the same edge compression. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq J] [DecidableEq V]
local notation "M" => Matrix V V ℂ

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem ginibreCompressedResidual_apply_volterra
    (D R X : M) (Q : Matrix V I ℂ) (F : Matrix V J ℂ)
    (C : Matrix J V ℂ) (T : Matrix J J ℂ) (hQ : Qᴴ*F=0)
    (hR : R*D=1+F*C) (hX : X*F=F*T) :
    Qᴴ*(X*R)*D*Q=Qᴴ*X*Q := by
  calc
    _ = Qᴴ*X*(R*D)*Q := by simp only [Matrix.mul_assoc]
    _ = Qᴴ*X*Q+(Qᴴ*F)*T*C*Q := by
      rw [hR,Matrix.mul_assoc Qᴴ X (1+F*C),Matrix.mul_add,Matrix.mul_one,
        Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc X F C,hX]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero]

def ginibreSpecialGradeSite
    (B Θ K D M₀ : M) (a ω : ℂ) (Q : Matrix V I ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Qᴴ*B*Q)
    (a • (Qᴴ*(Θ*D)*Q)+ω • (Qᴴ*M₀*Q))
    ((-star a) • (Qᴴ*(Θ*D)ᴴ*Q)-ω • (Qᴴ*M₀ᴴ*Q))
    (Qᴴ*(Dᴴ*K*D)*Q)

def ginibreSpecialGradeEdge
    (B Θ K M₀ R : M) (a ω : ℂ) (Q Y : Matrix V I ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (Qᴴ*B*Q)
    (a • (Qᴴ*Θ*Y)+ω • (Qᴴ*(M₀*R)*Y))
    ((-star a) • (Yᴴ*Θᴴ*Q)-ω • (Yᴴ*(M₀*R)ᴴ*Q))
    (Yᴴ*K*Y)

omit [DecidableEq V] in
theorem det_ginibreSpecialGradeSite
    (B Θ K D M₀ R : M) (a ω : ℂ) (Q Y : Matrix V I ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hR : Qᴴ*(M₀*R)*D*Q=Qᴴ*M₀*Q) :
    (ginibreSpecialGradeSite B Θ K D M₀ a ω Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (ginibreSpecialGradeEdge B Θ K M₀ R a ω Q Y).det := by
  let S := Yᴴ*D*Q
  have hAdj : Qᴴ*Dᴴ=Sᴴ*Yᴴ := by
    have hh : D*Q=Y*S := hRan
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hh
  have hPush (U : M) : Qᴴ*(U*D)*Q=(Qᴴ*U*Y)*S := by
    have h : Qᴴ*(U*D)*Q=(Qᴴ*U)*(D*Q) := by simp only [Matrix.mul_assoc]
    rw [h,hRan]
    simp only [S,Matrix.mul_assoc]
  have hBack (U : M) : Qᴴ*(U*D)ᴴ*Q=Sᴴ*(Yᴴ*Uᴴ*Q) := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (Qᴴ*Dᴴ)*Uᴴ*Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAdj]; simp only [Matrix.mul_assoc]
  have hM : Qᴴ*M₀*Q=(Qᴴ*(M₀*R)*Y)*S := by
    rw [← hR]
    simpa only [Matrix.mul_assoc] using hPush (M₀*R)
  have hM' : Qᴴ*M₀ᴴ*Q=Sᴴ*(Yᴴ*(M₀*R)ᴴ*Q) := by
    have h := congrArg Matrix.conjTranspose hR
    have h' : Qᴴ*((M₀*R)*D)ᴴ*Q=Qᴴ*M₀ᴴ*Q := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using h
    rw [← h',hBack]
  have hK : Qᴴ*(Dᴴ*K*D)*Q=Sᴴ*(Yᴴ*K*Y)*S := by
    have h : Qᴴ*(Dᴴ*K*D)*Q=(Qᴴ*Dᴴ)*K*(D*Q) := by simp only [Matrix.mul_assoc]
    rw [h,hAdj,hRan]
    simp only [S,Matrix.mul_assoc]
  have hTop : a • (Qᴴ*(Θ*D)*Q)+ω • (Qᴴ*M₀*Q) =
      (a • (Qᴴ*Θ*Y)+ω • (Qᴴ*(M₀*R)*Y))*S := by
    rw [hPush Θ,hM,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
  have hBot : (-star a) • (Qᴴ*(Θ*D)ᴴ*Q)-ω • (Qᴴ*M₀ᴴ*Q) =
      Sᴴ*((-star a) • (Yᴴ*Θᴴ*Q)-ω • (Yᴴ*(M₀*R)ᴴ*Q)) := by
    rw [hBack Θ,hM',Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul]
  rw [ginibreSpecialGradeSite,ginibreSpecialGradeEdge,hTop,hBot,hK]
  exact det_ginibreEdgeCongruence _ _ _ _ S

end NHBandPoisson
