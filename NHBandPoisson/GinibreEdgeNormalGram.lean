module

public import NHBandPoisson.GinibreEdgeRankCompletion

/-! The normal Gram determines the squared modulus of the compressed edge determinant. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "A" => I ⊕ J
local notation "M" => Matrix A A ℂ

private theorem ginibre_normSq_det_mul_of_normalized
    (B R : Matrix J J ℂ) (hB : Bᴴ=B) (hR : Rᴴ*B*R=1) :
    (‖(B*R).det‖^2:ℂ)=B.det := by
  have hb : star B.det=B.det := by rw [← Matrix.det_conjTranspose,hB]
  have hr : star R.det*B.det*R.det=1 := by
    have h := congrArg Matrix.det hR
    simpa only [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] using h
  have hC : (B*R).det*star (B*R).det=B.det := by
    rw [Matrix.det_mul,star_mul,hb]
    calc
      _ = B.det*(star R.det*B.det*R.det) := by ring
      _ = _ := by rw [hr,mul_one]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hC
  exact_mod_cast hC

theorem ginibreEdgeCompression_det_normSq
    (G S : M) (g : Matrix I I ℂ) (q Q Y : Matrix A I ℂ) (v : Matrix A J ℂ)
    (R : Matrix J J ℂ) (hS : IsUnit S.det)
    (h : Matrix.fromCols q v∈Matrix.unitaryGroup A ℂ)
    (hG : (Matrix.fromCols q v)ᴴ*G*Matrix.fromCols q v=Matrix.fromBlocks g 0 0 0)
    (hGv : G*v=0) (hvG : vᴴ*G=0)
    (hQV : Matrix.fromCols Q (S*v)∈Matrix.unitaryGroup A ℂ)
    (hYW : Matrix.fromCols Y (S⁻¹ᴴ*v*R)∈Matrix.unitaryGroup A ℂ) :
    let D := S*G*S⁻¹
    let B := vᴴ*S⁻¹*S⁻¹ᴴ*v
    (‖(Yᴴ*D*Q).det‖^2:ℂ)=(‖g.det‖^2:ℂ)*B.det := by
  let V := S*v
  let W := S⁻¹ᴴ*v*R
  let D := S*G*S⁻¹
  let B := vᴴ*S⁻¹*S⁻¹ᴴ*v
  let X := S⁻¹*W
  let T := Vᴴ*S
  change (‖(Yᴴ*D*Q).det‖^2:ℂ)=(‖g.det‖^2:ℂ)*B.det
  have hLeft : S⁻¹*S=1 := Matrix.nonsing_inv_mul _ hS
  have hRight : S*S⁻¹=1 := Matrix.mul_nonsing_inv _ hS
  have hDV : D*V=0 := by
    unfold D V
    rw [Matrix.mul_assoc (S*G) S⁻¹ (S*v),
      ← Matrix.mul_assoc S⁻¹ S v,hLeft,Matrix.one_mul,Matrix.mul_assoc S G v,hGv,Matrix.mul_zero]
  have hWD : Wᴴ*D=0 := by
    simp only [W,D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = Rᴴ*(vᴴ*(S⁻¹*S)*G)*S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLeft,Matrix.mul_one,hvG,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨_,hVV,_⟩ := ginibreFrameGram Q V hQV
  obtain ⟨_,hWW,_⟩ := ginibreFrameGram Y W hYW
  have hTV : T*v=1 := by
    unfold T
    rw [Matrix.mul_assoc]
    exact hVV
  have hBR : vᴴ*X=B*R := by simp only [X,W,B,Matrix.mul_assoc]
  have hN : Rᴴ*B*R=1 := by
    calc
      _ = Wᴴ*W := by
        simp only [B,W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := hWW
  have hB : Bᴴ=B := by
    simp only [B,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hSim : D+W*Vᴴ=S*(G+X*T)*S⁻¹ := by
    simp only [D,X,T,Matrix.mul_add,Matrix.add_mul]
    have hh : S*((S⁻¹*W)*(Vᴴ*S))*S⁻¹=(S*S⁻¹)*W*Vᴴ*(S*S⁻¹) := by simp only [Matrix.mul_assoc]
    rw [hh,hRight,Matrix.one_mul,Matrix.mul_one]
  have hDet : (D+W*Vᴴ).det=(G+X*T).det := by
    rw [hSim,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hRight,
      Matrix.det_one,one_mul]
  have hn : ‖(Yᴴ*D*Q).det‖=‖g.det‖*‖(B*R).det‖ := by
    rw [← norm_det_ginibreKernelFrameCompletion D Q Y V W hQV hYW hDV hWD,hDet,
      norm_det_ginibreRankCompletionInBasis G g q v X T h hG hTV,hBR]
  rw [hn,Complex.ofReal_mul,mul_pow,ginibre_normSq_det_mul_of_normalized B R hB hN]

end NHBandPoisson
