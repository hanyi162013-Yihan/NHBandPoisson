module

public import NHBandPoisson.GinibreAffineMatrixControl
public import NHBandPoisson.GinibreLocalSpecialCoefficients

/-! Linear terms of the local special-Gaussian means and covariance blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F]
local notation "M" => Matrix F F ℂ

theorem ginibreLocalSpecialEdgeCovariance_eq_blocks (g h : M) :
    let G := h*hᴴ
    let S := (ginibreLocalSpecialWeight g h)⁻¹
    ginibreLocalSpecialEdgeCovariance g h =
      Matrix.fromBlocks
        ((1/3:ℂ) • (1:M)-(1/9:ℂ) • (gᴴ*S*g))
        ((1/9:ℂ) • (gᴴ*S*G))
        ((1/9:ℂ) • (Gᴴ*S*g))
        ((1/3:ℂ) • G-(1/9:ℂ) • (Gᴴ*S*G)) := by
  intro G S
  let Z := Matrix.fromCols (-g) G
  have hStar : Zᴴ=Matrix.fromRows (-gᴴ) Gᴴ := by
    ext (i|i) j <;> simp [Z,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr]
  have hStack : Zᴴ*S*Z=
      Matrix.fromBlocks (gᴴ*S*g) (-(gᴴ*S*G)) (-(Gᴴ*S*g)) (Gᴴ*S*G) := by
    rw [hStar,Matrix.fromRows_mul,show Z=Matrix.fromCols (-g) G from rfl,Matrix.fromRows_mul_fromCols]
    simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  change (1/3:ℂ) • Matrix.fromBlocks (1:M) 0 0 G-(1/9:ℂ) • (Zᴴ*S*Z)=_
  rw [hStack,Matrix.fromBlocks_smul,Matrix.fromBlocks_smul]
  ext (i|i) (j|j) <;>
    simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]

private theorem ginibreLocalSpecialWeight_affine [Nonempty F] (g h : M) {r : ℝ} (hr : 0≤r) (hr₁ : r≤1)
    (hg : ‖g-1‖≤r) (hh : ‖h-1‖≤r) :
    let X := g-1
    let Y := h-1
    let H := Y+Yᴴ
    let D := (1/3:ℂ) • (X+Xᴴ+H)
    GinibreAffineMatrixControl r 1 g 1 X ∧
    GinibreAffineMatrixControl r 6 (h*hᴴ) 1 H ∧
    GinibreAffineMatrixControl r 4 (ginibreLocalSpecialWeight g h) 1 D := by
  intro X Y H D
  have hg₀ : GinibreAffineMatrixControl r 1 g 1 X := by
    simpa only [X,add_sub_cancel] using GinibreAffineMatrixControl.perturbation (1:M) (g-1) hg
  have hh₀ : GinibreAffineMatrixControl r 1 h 1 Y := by
    simpa only [Y,add_sub_cancel] using GinibreAffineMatrixControl.perturbation (1:M) (h-1) hh
  have hGram (v P : M) (hv : GinibreAffineMatrixControl r 1 v 1 P) :
      GinibreAffineMatrixControl r 6 (v*vᴴ) 1 (P+Pᴴ) := by
    simpa only [Matrix.conjTranspose_one,norm_one,Matrix.one_mul,Matrix.mul_one,add_comm Pᴴ P,
      show (1:ℝ)*1+1*1+4*1*1=6 by norm_num] using hv.mul hv.conjTranspose hr hr₁
  have hg₁ := hGram g X hg₀
  have hh₁ := hGram h Y hh₀
  refine ⟨hg₀,hh₁,?_⟩
  have h0 : ((1/3:ℂ) • ((1:M)+1+1))=(1:M) := by
    rw [← one_smul ℂ (1:M),← add_smul,← add_smul,smul_smul]
    norm_num
  have h1 : ‖(1/3:ℂ)‖*((6:ℝ)+6)=4 := by norm_num [norm_div]
  have h := ((hg₁.add (GinibreAffineMatrixControl.const (1:M) r)).add hh₁).smul (1/3)
  simpa only [h0,add_zero,h1,ginibreLocalSpecialWeight,ginibreTripleWeight,D,H] using h

set_option maxHeartbeats 4200000 in
theorem ginibreLocalSpecialCoefficients_affine [Nonempty F] (g h : M) {r : ℝ} (hr : 0≤r)
    (hr' : r≤1/16) (hg : ‖g-1‖≤r) (hh : ‖h-1‖≤r) :
    let X := g-1
    let Y := h-1
    let H := Y+Yᴴ
    let D := (1/3:ℂ) • (X+Xᴴ+H)
    let K := ginibreLocalSpecialEdgeCovariance g h
    let C : ℝ := 1000000
    GinibreAffineMatrixControl r C (ginibreLocalSpecialThetaLeft g h) ((1/3:ℂ) • (1:M))
      ((1/3:ℂ) • (X-D)) ∧
    GinibreAffineMatrixControl r C (ginibreLocalSpecialThetaRight g h) ((-1/3:ℂ) • (1:M))
      ((-1/3:ℂ) • (H-D)) ∧
    GinibreAffineMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:M))
      ((-1/9:ℂ) • (Xᴴ+X-D)) ∧
    GinibreAffineMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:M))
      ((1/9:ℂ) • (Xᴴ+H-D)) ∧
    GinibreAffineMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:M))
      ((1/9:ℂ) • (H+X-D)) ∧
    GinibreAffineMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:M))
      ((1/3:ℂ) • H-(1/9:ℂ) • (H+H-D)) := by
  intro X Y H D K C
  have hr₁ : r≤1 := hr'.trans (by norm_num)
  obtain ⟨hg₀,hh₀,hS⟩ := ginibreLocalSpecialWeight_affine g h hr hr₁ hg hh
  let S := (ginibreLocalSpecialWeight g h)⁻¹
  have hSinv : GinibreAffineMatrixControl r 132 S 1 (-D) := by
    have hi := hS.inv_one hr hr₁ (by linarith : 2*4*r≤1/2)
    convert hi using 1
    norm_num
  have hGS : (h*hᴴ)ᴴ=h*hᴴ := by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hTriple {A B : M} {A₁ B₁ : M} {a b : ℝ}
      (hA : GinibreAffineMatrixControl r a A 1 A₁) (hB : GinibreAffineMatrixControl r b B 1 B₁) :
      GinibreAffineMatrixControl r ((a+132+4*a*132)+b+4*(a+132+4*a*132)*b)
        (A*S*B) 1 (A₁+B₁-D) := by
    have h := (hA.mul hSinv hr hr₁).mul hB hr hr₁
    have he : B₁+(-D+A₁)=A₁+B₁-D := by abel
    simpa only [norm_one,mul_one,one_mul,he] using h
  have hgS : GinibreAffineMatrixControl r 1 gᴴ 1 Xᴴ :=
    by simpa only [Matrix.conjTranspose_one] using hg₀.conjTranspose
  have hLeft := (hSinv.mul hg₀ hr hr₁).smul (1/3)
  have hRight := (hSinv.mul hh₀ hr hr₁).smul (-1/3)
  have h11 := (GinibreAffineMatrixControl.const (1:M) r |>.smul (1/3)).sub
    ((hTriple hgS hg₀).smul (1/9))
  have h12 := (hTriple hgS hh₀).smul (1/9)
  have h21 := (hTriple hh₀ hg₀).smul (1/9)
  have h22 := (hh₀.smul (1/3)).sub ((hTriple hh₀ hh₀).smul (1/9))
  have hFlat : (1/3:ℂ) • (1:M)-(1/9:ℂ) • (1:M)=(2/9:ℂ) • (1:M) := by
    rw [← sub_smul]
    norm_num
  have hL (P : M) : P+(-D)=P-D := sub_eq_add_neg _ _ |>.symm
  unfold K
  rw [ginibreLocalSpecialEdgeCovariance_eq_blocks]
  simp only [Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂,hGS]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (by simpa only [ginibreLocalSpecialThetaLeft,Matrix.one_mul,Matrix.mul_one,hL] using hLeft :
      GinibreAffineMatrixControl r _ _ _ _).weaken (D:=C) hr (by unfold C; norm_num [norm_div])
  · exact (by simpa only [ginibreLocalSpecialThetaRight,Matrix.one_mul,Matrix.mul_one,hL] using hRight :
      GinibreAffineMatrixControl r _ _ _ _).weaken (D:=C) hr (by unfold C; norm_num [norm_div])
  · simpa only [hFlat,smul_zero,zero_sub,neg_div,neg_smul] using h11.weaken (D:=C) hr (by unfold C; norm_num [norm_div])
  · exact h12.weaken (D:=C) hr (by unfold C; norm_num [norm_div])
  · exact h21.weaken (D:=C) hr (by unfold C; norm_num [norm_div])
  · simpa only [hFlat] using h22.weaken (D:=C) hr (by unfold C; norm_num [norm_div])

end NHBandPoisson
