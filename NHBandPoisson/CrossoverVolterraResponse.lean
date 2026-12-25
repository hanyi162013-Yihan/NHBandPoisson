module

public import NHBandPoisson.CrossoverPathEquation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The response of the causal path equation yields the finite Schur
matrix in Section 15.2. The determinant identity holds for singular
responses as well. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "G" => ComplexUnitary (Fin k)
local notation "P" => (Fin k×Fin k)
local notation "A" => (P ⊕ P)
local notation "B" => Matrix A A ℂ
local notation "J" => Icc (0:ℝ) 1

/-- Coordinate sign change between the causal equation and the ODE. -/
def crossoverCausalSign (k : ℕ) :
    Matrix ((Fin k×Fin k)⊕(Fin k×Fin k)) ((Fin k×Fin k)⊕(Fin k×Fin k)) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

private theorem crossoverCausalSign_sq (k : ℕ) :
    crossoverCausalSign k*crossoverCausalSign k=1 := by
  simp [crossoverCausalSign,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]

private theorem crossoverCausalSign_anticommute (τ : ℝ) (D Z F : M) (U : G) :
    crossoverCausalSign k*crossoverPathCoefficient τ D Z F U=
      -(crossoverPathCoefficient τ D Z F U)*crossoverCausalSign k := by
  unfold crossoverPathCoefficient crossoverCausalSign
  rw [Matrix.mul_smul,← smul_neg,Matrix.smul_mul,Matrix.neg_mul,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]
  simp

/-- The two rows of the Volterra problem, with their initial values
in the columns of the matrix (V). -/
theorem crossoverCausal_response_integral (τ : ℝ) (D Z : M) (F : ℝ → M) (U : ℝ → G)
    (Φ : ℝ → B) (hΦ : CrossoverPathSolves τ D Z F U Φ)
    (hC : ContinuousOn (fun s ↦ crossoverPathCoefficient τ D Z (F s) (U s)) J)
    (V : B) :
    let S := crossoverCausalSign k
    let Ψ (s : ℝ) := S*Φ s*S*V
    ∀ t ∈ J, Ψ t=V-∫ s in (0:ℝ)..t, crossoverPathCoefficient τ D Z (F s) (U s)*Ψ s := by
  intro S Ψ t ht
  let C (s : ℝ) := crossoverPathCoefficient τ D Z (F s) (U s)
  let L : B →L[ℂ] B :=
    ({ toFun := fun Y ↦ S*Y*S*V
       map_add' := fun _ _ ↦ by simp only [Matrix.mul_add,Matrix.add_mul]
       map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] } :
      B →ₗ[ℂ] B).toContinuousLinearMap
  have hD (s : ℝ) (hs : s∈J) : HasDerivWithinAt Ψ (-(C s*Ψ s)) J s := by
    have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hΦ.2 s hs)
    rw [show Ψ=(L.restrictScalars ℝ) ∘ Φ from rfl]
    convert h using 1
    change -(C s*(S*Φ s*S*V))=S*(C s*Φ s)*S*V
    rw [← Matrix.mul_assoc S, crossoverCausalSign_anticommute τ D Z (F s) (U s)]
    simp only [Matrix.neg_mul,Matrix.mul_assoc]
    rfl
  have hCont : ContinuousOn Ψ J := fun s hs ↦ (hD s hs).continuousWithinAt
  have hDerivCont : ContinuousOn (fun s ↦ -(C s*Ψ s)) J := (hC.mul hCont).neg
  have hSub : Icc (0:ℝ) t ⊆ J := Icc_subset_Icc_right ht.2
  have hFT := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (hCont.mono hSub) (fun x hx ↦ ((hD x (hSub (mem_Icc_of_Ioo hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))).hasDerivWithinAt)
    ((hDerivCont.mono hSub).intervalIntegrable_of_Icc ht.1)
  have hInit : Ψ 0=V := by
    unfold Ψ
    rw [hΦ.1,Matrix.mul_one,crossoverCausalSign_sq,Matrix.one_mul]
  rw [hInit,intervalIntegral.integral_neg] at hFT
  calc
    Ψ t=(Ψ t-V)+V := by abel
    _=_ := by rw [← hFT]; abel

private theorem crossoverMatrixPathIntegral_eq_integral (Y : ℝ → B)
    (hY : IntervalIntegrable Y volume 0 1) :
    crossoverMatrixPathIntegral Y=∫ t in (0:ℝ)..1, Y t := by
  ext i j
  let L : B →L[ℂ] ℂ :=
    ({ toFun := fun Z ↦ Z i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      B →ₗ[ℂ] ℂ).toContinuousLinearMap
  exact L.intervalIntegral_comp_comm hY

private theorem crossoverMatrixPathIntegral_sandwich (Y : ℝ → B) (hY : ContinuousOn Y J)
    (S T : B) :
    crossoverMatrixPathIntegral (fun t ↦ S*Y t*T)=S*crossoverMatrixPathIntegral Y*T := by
  let L : B →L[ℂ] B :=
    ({ toFun := fun Z ↦ S*Z*T
       map_add' := fun _ _ ↦ by simp only [Matrix.mul_add,Matrix.add_mul]
       map_smul' := fun _ _ ↦ by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] } :
      B →ₗ[ℂ] B).toContinuousLinearMap
  have hYI : IntervalIntegrable Y volume 0 1 := hY.intervalIntegrable_of_Icc zero_le_one
  have hLY : ContinuousOn (fun t ↦ L (Y t)) J := L.continuous.comp_continuousOn hY
  change crossoverMatrixPathIntegral (fun t ↦ L (Y t))=L (crossoverMatrixPathIntegral Y)
  rw [crossoverMatrixPathIntegral_eq_integral _ (hLY.intervalIntegrable_of_Icc zero_le_one),
    crossoverMatrixPathIntegral_eq_integral Y hYI]
  exact L.intervalIntegral_comp_comm hYI

/-- The determinant of the constant-component response after
pulling out the two radial-normalization factors. -/
theorem crossoverCausal_response_det (P₀ Q₀ : ℝ → Matrix P P ℂ)
    (Φ : ℝ → B) (R : Matrix P P ℂ) (c : ℂ)
    (hY : ContinuousOn (fun t ↦ Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*Φ t) J) :
    let S := crossoverCausalSign k
    let V : B := Matrix.fromBlocks 1 0 0 (c • R)
    (crossoverMatrixPathIntegral
      (fun t ↦ V*Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*(S*Φ t*S*V))).det=
      c^(2*Fintype.card P)*R.det^2*
        (crossoverMatrixPathIntegral (fun t ↦ Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*Φ t)).det := by
  intro S V
  let Y (t : ℝ) : B := Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*Φ t
  have hComm (t : ℝ) :
      Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*S=S*Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t) := by
    simp [S,crossoverCausalSign,Matrix.fromBlocks_multiply]
  have hEq : (fun t ↦ V*Matrix.fromBlocks (P₀ t) 0 0 (Q₀ t)*(S*Φ t*S*V))=
      fun t ↦ (V*S)*Y t*(S*V) := by
    funext t
    rw [← Matrix.mul_assoc _ (S*Φ t*S) V,← Matrix.mul_assoc _ (S*Φ t) S,
      ← Matrix.mul_assoc _ S (Φ t),Matrix.mul_assoc V _ S,hComm]
    simp only [Y,Matrix.mul_assoc]
  have hS : S.det*S.det=1 := by rw [← Matrix.det_mul,crossoverCausalSign_sq,Matrix.det_one]
  have hV : V.det=c^(Fintype.card P)*R.det := by
    simp only [V,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,Matrix.det_smul]
  rw [hEq,crossoverMatrixPathIntegral_sandwich Y hY,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,hV,
    show 2*Fintype.card P=Fintype.card P+Fintype.card P by omega,pow_add,pow_two]
  calc
    _ = (S.det*S.det)*((c^Fintype.card P*c^Fintype.card P)*(R.det*R.det)*(crossoverMatrixPathIntegral Y).det) := by ring
    _ = _ := by rw [hS,one_mul]

/-- The normal-border factors are canceled by the gradient and flat
border normalization in the Schur flag. -/
theorem crossoverCausal_normalized_response_det (F : ℝ → M) (U : ℝ → G)
    (Φ : ℝ → B) (R H : Matrix P P ℂ) (c : ℂ)
    (hc : c^2=3/2) (hR : R*R*H=1)
    (hY : ContinuousOn (fun t ↦ Matrix.fromBlocks (crossoverPositiveTensor (F t) (U t)) 0 0
      (crossoverInverseTensor (F t) (U t))*Φ t) J) :
    let S := crossoverCausalSign k
    let V : B := Matrix.fromBlocks 1 0 0 (c • R)
    (2/3:ℂ)^(Fintype.card P)*H.det*
      (crossoverMatrixPathIntegral (fun t ↦ V*
        Matrix.fromBlocks (crossoverPositiveTensor (F t) (U t)) 0 0
          (crossoverInverseTensor (F t) (U t))*(S*Φ t*S*V))).det=
      crossoverPathDeterminant F U Φ := by
  intro S V
  rw [crossoverCausal_response_det _ _ Φ R c hY,pow_mul,hc]
  unfold crossoverPathDeterminant
  have hRdet : R.det^2*H.det=1 := by
    rw [pow_two,← Matrix.det_mul,← Matrix.det_mul,hR,Matrix.det_one]
  calc
    _ = (((2/3:ℂ)*(3/2))^(Fintype.card P))*(R.det^2*H.det)*
        (crossoverMatrixPathIntegral (fun t ↦ Matrix.fromBlocks (crossoverPositiveTensor (F t) (U t)) 0 0
          (crossoverInverseTensor (F t) (U t))*Φ t)).det := by rw [mul_pow]; ring
    _ = _ := by rw [hRdet]; norm_num

end NHBandPoisson
