module

public import NHBandPoisson.GinibreQuadraticMatrixControl
public import NHBandPoisson.GinibreLocalSpecialLinear

/-! The matrix-valued positive edge blocks have a uniform quadratic
expansion in the two relative frame perturbations. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 10000000 in
theorem ginibreLocalSpecialEdgeCovariance_quadratic (g h : M) {r : ℝ}
    (hr : 0≤r) (hr' : r≤1/100) (hg : ‖g-1‖≤r) (hh : ‖h-1‖≤r) :
    let B := g-1
    let X := h-1
    let H₁ := X+Xᴴ
    let H₂ := X*Xᴴ
    let D₁ := (1/3:ℂ) • (B+Bᴴ+H₁)
    let D₂ := (1/3:ℂ) • (B*Bᴴ+H₂)
    let N₁ := -D₁
    let N₂ := D₁^2-D₂
    let K := ginibreLocalSpecialEdgeCovariance g h
    let C : ℝ := 10^9
    GinibreQuadraticMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:M))
      ((-((1:ℂ)/9)) • (Bᴴ+N₁+B))
      ((-((1:ℂ)/9)) • (Bᴴ*N₁+N₂+(Bᴴ+N₁)*B)) ∧
    GinibreQuadraticMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:M))
      ((1/9:ℂ) • (Bᴴ+N₁+H₁))
      ((1/9:ℂ) • (Bᴴ*N₁+N₂+(Bᴴ+N₁)*H₁+H₂)) ∧
    GinibreQuadraticMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:M))
      ((1/9:ℂ) • (H₁+N₁+B))
      ((1/9:ℂ) • (H₂+H₁*N₁+N₂+(H₁+N₁)*B)) ∧
    GinibreQuadraticMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:M))
      ((1/3:ℂ) • H₁-(1/9:ℂ) • (H₁+N₁+H₁))
      ((1/3:ℂ) • H₂-(1/9:ℂ) • (H₂+H₁*N₁+N₂+(H₁+N₁)*H₁+H₂)) := by
  intro B X H₁ H₂ D₁ D₂ N₁ N₂ K C
  have hr₁ : r≤1 := hr'.trans (by norm_num)
  let T := ginibreLocalSpecialWeight g h
  let S := T⁻¹
  let G := h*hᴴ
  have hU (u : M) (hu : ‖u-1‖≤r) : GinibreQuadraticMatrixControl r 1 u 1 (u-1) 0 := by
    exact ⟨zero_le_one,by rw [norm_one],by simpa using hu,
      by simpa using sq_nonneg r,by simp [pow_nonneg hr]⟩
  have hOne : GinibreQuadraticMatrixControl r 1 (1:M) 1 0 0 := by
    simpa only [norm_one] using GinibreQuadraticMatrixControl.const r hr (1:M)
  have hGram (u : M) (hu : ‖u-1‖≤r) :
      GinibreQuadraticMatrixControl r 10 (u*uᴴ) 1 (u-1+(u-1)ᴴ) ((u-1)*(u-1)ᴴ) := by
    simpa only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero,one_mul,mul_one,
      zero_mul,mul_zero,zero_add,add_zero,add_comm ((u-1)ᴴ) (u-1)] using
      (hU u hu).mul (hU u hu).conjTranspose hr hr₁
  have hG : GinibreQuadraticMatrixControl r 10 G 1 H₁ H₂ := hGram h hh
  have hG' : GinibreQuadraticMatrixControl r 10 Gᴴ 1 H₁ H₂ := by
    rwa [show Gᴴ=G from by unfold G; rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]]
  have hF := hGram g hg
  have hT : GinibreQuadraticMatrixControl r 7 T 1 D₁ D₂ := by
    have hAux := ((hF.add hOne).add hG).smul (1/3)
    have hThree : (1/3:ℂ) • ((1:M)+1+1)=1 := by
      have h : (1:M)+1+1=(3:ℂ) • (1:M) := by
        rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]
      rw [h,smul_smul]
      norm_num
    rw [show ‖(1/3:ℂ)‖*((10:ℝ)+1+10)=7 by norm_num [norm_div]] at hAux
    simpa only [T,ginibreLocalSpecialWeight,ginibreTripleWeight,hThree,D₁,D₂,B,add_zero,G] using hAux
  let D : ℝ := 1+7+9*7^2+54*7^3
  have hS : GinibreQuadraticMatrixControl r D S 1 N₁ N₂ :=
    hT.inv_one hr hr₁ (by linarith)
  have hTr (u v u₁ u₂ v₁ v₂ : M) {A₀ B₀ : ℝ}
      (hu : GinibreQuadraticMatrixControl r A₀ u 1 u₁ u₂)
      (hv : GinibreQuadraticMatrixControl r B₀ v 1 v₁ v₂) :
      GinibreQuadraticMatrixControl r (100*A₀*D*B₀) (u*S*v) 1
        (u₁+N₁+v₁) (u₂+u₁*N₁+N₂+(u₁+N₁)*v₁+v₂) := by
    have hAux := (hu.mul hS hr hr₁).mul hv hr hr₁
    simp only [one_mul,mul_one] at hAux
    rw [show N₁+u₁=u₁+N₁ by abel,show v₁+(u₁+N₁)=u₁+N₁+v₁ by abel] at hAux
    rw [show v₂+(u₁+N₁)*v₁+(N₂+u₁*N₁+u₂)=u₂+u₁*N₁+N₂+(u₁+N₁)*v₁+v₂ by abel] at hAux
    rw [show 10*(10*A₀*D)*B₀=100*A₀*D*B₀ by ring] at hAux
    exact hAux
  have hg' : GinibreQuadraticMatrixControl r 1 gᴴ 1 Bᴴ 0 := by
    simpa only [Matrix.conjTranspose_one,Matrix.conjTranspose_zero] using (hU g hg).conjTranspose
  have h₁ := hTr gᴴ g Bᴴ 0 B 0 hg' (hU g hg)
  have h₂ := hTr gᴴ G Bᴴ 0 H₁ H₂ hg' hG
  have h₃ := hTr Gᴴ g H₁ H₂ B 0 hG' (hU g hg)
  have h₄ := hTr Gᴴ G H₁ H₂ H₁ H₂ hG' hG
  have hBlocks := ginibreLocalSpecialEdgeCovariance_eq_blocks g h
  change K=Matrix.fromBlocks ((1/3:ℂ) • (1:M)-(1/9:ℂ) • (gᴴ*S*g))
    ((1/9:ℂ) • (gᴴ*S*G)) ((1/9:ℂ) • (Gᴴ*S*g))
    ((1/3:ℂ) • G-(1/9:ℂ) • (Gᴴ*S*G)) at hBlocks
  have hFlat : (1/3:ℂ) • (1:M)-(1/9:ℂ) • (1:M)=(2/9:ℂ) • (1:M) := by
    rw [← sub_smul]
    norm_num
  rw [hBlocks,Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂]
  refine ⟨?_,?_,?_,?_⟩
  · have hA := (hOne.smul (1/3)).sub (h₁.smul (1/9))
    simp only [zero_add,add_zero,smul_zero,hFlat,zero_sub,← neg_smul] at hA
    exact hA.weaken (D:=C) hr (by norm_num [C,D,norm_div])
  · have hA := h₂.smul (1/9)
    simp only [zero_add] at hA
    exact hA.weaken (D:=C) hr (by norm_num [C,D,norm_div])
  · have hA := h₃.smul (1/9)
    simp only [add_zero] at hA
    exact hA.weaken (D:=C) hr (by norm_num [C,D,norm_div])
  · have hA := (hG.smul (1/3)).sub (h₄.smul (1/9))
    rw [hFlat] at hA
    exact hA.weaken (D:=C) hr (by norm_num [C,D,norm_div])

end NHBandPoisson
