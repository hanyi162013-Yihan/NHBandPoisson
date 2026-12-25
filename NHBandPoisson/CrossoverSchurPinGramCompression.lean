module

public import NHBandPoisson.CrossoverSchurPinFloorTrace
public import NHBandPoisson.GinibreRowConstraintDeterminant

/-! Bounding a floored singular-value product by a normalized Gram
determinant gives a multiplicative radial bound after compression. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace NHBandPoisson

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem det_re_one_add_compressedGram_le (U : Matrix ι κ ℂ) (A : Matrix ι ι ℂ)
    (hP : ((1:Matrix ι ι ℂ)-U*Uᴴ).PosSemidef) :
    let C := Uᴴ*A*U
    (1+C*Cᴴ).det.re ≤ (1+A*Aᴴ).det.re := by
  intro C
  let B := A*U
  have h₁ : (1+Cᴴ*C).det.re ≤ (1+Bᴴ*B).det.re := by
    apply det_re_le_det_re_of_posDef_sub_posSemidef (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self C))
    have hh := hP.conjTranspose_mul_mul_same B
    have hid : C=Uᴴ*B := Matrix.mul_assoc _ _ _
    rw [hid,Matrix.conjTranspose_mul Uᴴ B,Matrix.conjTranspose_conjTranspose]
    convert hh using 1
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  have h₂ : (1+B*Bᴴ).det.re ≤ (1+A*Aᴴ).det.re := by
    apply det_re_le_det_re_of_posDef_sub_posSemidef (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose B))
    have hh := hP.mul_mul_conjTranspose_same A
    dsimp only [B]
    rw [Matrix.conjTranspose_mul]
    convert hh using 1
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  rw [Matrix.det_one_add_mul_comm C Cᴴ]
  rw [Matrix.det_one_add_mul_comm Bᴴ B] at h₁
  exact h₁.trans h₂

theorem crossoverSchurPinFlooredProduct_le_gramDet (A : Matrix ι ι ℂ) {η : ℝ} (hSmall : η^2 ≤ 1/4) :
    crossoverSchurPinFlooredProduct A η ≤ ((1+A*Aᴴ).det.re/(2:ℝ)^Fintype.card ι)^2 := by
  let G := A*Aᴴ
  let h := Matrix.posSemidef_self_mul_conjTranspose A
  let u := h.isHermitian.eigenvectorUnitary
  let e := crossoverSchurPinGramEigenvalue A
  have hSp : G=u.val*Matrix.diagonal (fun i ↦ (e i:ℂ))*u.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,Unitary.coe_star,Matrix.star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal,G,e,crossoverSchurPinGramEigenvalue,u,h] using h.isHermitian.spectral_theorem
  have hD : Matrix.diagonal (fun i ↦ ((1+e i:ℝ):ℂ)) =
      1+Matrix.diagonal (fun i ↦ (e i:ℂ)) := by
    ext i j
    by_cases hh : i=j <;> simp [hh]
  have hd : (1+A*Aᴴ).det.re = ∏ i, (1+e i) := by
    change (1+G).det.re=_
    have he : (1+G)=u.val*Matrix.diagonal (fun i ↦ ((1+e i:ℝ):ℂ))*u.valᴴ := by
      rw [hD,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,complexUnitary_mul_conjTranspose,← hSp]
    have hU : u.val.det*u.valᴴ.det=1 := by rw [← Matrix.det_mul,complexUnitary_mul_conjTranspose,Matrix.det_one]
    rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hU,one_mul,Matrix.det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  rw [hd,← Finset.card_univ,← Finset.prod_const (b:=(2:ℝ)),← Finset.prod_div_distrib,← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun i _ ↦ le_max_of_le_right (sq_nonneg η))
  intro i _
  have hn : 0≤e i := h.eigenvalues_nonneg i
  exact max_le (by nlinarith [sq_nonneg (e i-1)]) (by nlinarith [sq_nonneg (e i)])

end NHBandPoisson
