module

public import NHBandPoisson.GinibreQuadraticMatrixControl
public import NHBandPoisson.GinibreLocalSpecialLinear

/-! The positive edge covariance is obtained by substituting the
second-order jets of the relative frames into its block formula. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
local notation "M" => Matrix F F ℂ
local notation "B" => Matrix (F⊕F) (F⊕F) ℂ

def crossoverCenterPositiveCovarianceLinear (u v : M) : B :=
  let H := v+vᴴ
  let P := -((1/3:ℂ) • (u+uᴴ+H))
  Matrix.fromBlocks
    (-((1/9:ℂ) • (uᴴ+P+u))) ((1/9:ℂ) • (uᴴ+P+H))
    ((1/9:ℂ) • (H+P+u)) ((1/3:ℂ) • H-(1/9:ℂ) • (H+P+H))

def crossoverCenterPositiveCovarianceQuadratic (u U v V : M) : B :=
  let H := v+vᴴ
  let H' := Vᴴ+v*vᴴ+V
  let D := (1/3:ℂ) • (u+uᴴ+H)
  let E := (1/3:ℂ) • (Uᴴ+u*uᴴ+U+H')
  let P := -D
  let Q := D^2-E
  Matrix.fromBlocks
    (-((1/9:ℂ) • (Uᴴ+uᴴ*P+Q+(uᴴ+P)*u+U)))
    ((1/9:ℂ) • (Uᴴ+uᴴ*P+Q+(uᴴ+P)*H+H'))
    ((1/9:ℂ) • (H'+H*P+Q+(H+P)*u+U))
    ((1/3:ℂ) • H'-(1/9:ℂ) • (H'+H*P+Q+(H+P)*H+H'))

def crossoverPositiveThetaLinear (u v : M) : M×M :=
  let H := v+vᴴ
  let P := -((1/3:ℂ) • (u+uᴴ+H))
  ((1/3:ℂ) • (P+u),(-1/3:ℂ) • (P+H))

def crossoverPositiveThetaQuadratic (u U v V : M) : M×M :=
  let H := v+vᴴ
  let H' := Vᴴ+v*vᴴ+V
  let D := (1/3:ℂ) • (u+uᴴ+H)
  let E := (1/3:ℂ) • (Uᴴ+u*uᴴ+U+H')
  let P := -D
  let Q := D^2-E
  ((1/3:ℂ) • (Q+P*u+U),(-1/3:ℂ) • (Q+P*H+H'))

set_option maxHeartbeats 16500000 in
theorem exists_ginibreLocalSpecialCoefficients_quadratic_control (A : ℝ) (hA : 0<A) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ (g h u U v V : M) {r : ℝ}, 0≤r → r≤δ →
      GinibreQuadraticMatrixControl r A g 1 u U → GinibreQuadraticMatrixControl r A h 1 v V →
      let K := ginibreLocalSpecialEdgeCovariance g h
      let L := crossoverCenterPositiveCovarianceLinear u v
      let Q := crossoverCenterPositiveCovarianceQuadratic u U v V
      GinibreQuadraticMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:M)) L.toBlocks₁₁ Q.toBlocks₁₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:M)) L.toBlocks₁₂ Q.toBlocks₁₂ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:M)) L.toBlocks₂₁ Q.toBlocks₂₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:M)) L.toBlocks₂₂ Q.toBlocks₂₂ ∧
      GinibreQuadraticMatrixControl r C (ginibreLocalSpecialThetaLeft g h) ((1/3:ℂ) • (1:M))
        (crossoverPositiveThetaLinear u v).1 (crossoverPositiveThetaQuadratic u U v V).1 ∧
      GinibreQuadraticMatrixControl r C (ginibreLocalSpecialThetaRight g h) ((-1/3:ℂ) • (1:M))
        (crossoverPositiveThetaLinear u v).2 (crossoverPositiveThetaQuadratic u U v V).2 := by
  let A₁ := 10*A*A
  let A₂ := (A₁+1+A₁)/3
  let A₃ := 1+A₂+9*A₂^2+54*A₂^3
  let S := A+A₁
  let D := 100*S*A₃*S
  let C := 1+D+A₁+10*A₃*S
  have hA₁ : 0<A₁ := by unfold A₁; positivity
  have hA₂ : 0<A₂ := by unfold A₂; positivity
  have hA₃ : 0<A₃ := by unfold A₃; positivity
  have hS : 0<S := by unfold S; positivity
  have hD : 0<D := by unfold D; positivity
  have hC₁ : 0≤10*A₃*S := by positivity
  refine ⟨C,min 1 (1/(6*A₂)),by unfold C; positivity,lt_min zero_lt_one (by positivity),?_⟩
  intro g h u U v V r hr hδ hg hh K L Q
  have hr₁ : r≤1 := hδ.trans (min_le_left _ _)
  have hr₂ : 3*A₂*r≤1/2 := by
    have h := (le_div_iff₀ (show 0<6*A₂ by positivity)).mp (hδ.trans (min_le_right _ _))
    nlinarith only [h]
  let H := v+vᴴ
  let H' := Vᴴ+v*vᴴ+V
  let B₁ := (1/3:ℂ) • (u+uᴴ+H)
  let B₂ := (1/3:ℂ) • (Uᴴ+u*uᴴ+U+H')
  let N := -B₁
  let N' := B₁^2-B₂
  let G := h*hᴴ
  let W := (ginibreLocalSpecialWeight g h)⁻¹
  have hOne : GinibreQuadraticMatrixControl r 1 (1:M) 1 0 0 := by
    simpa only [norm_one] using GinibreQuadraticMatrixControl.const r hr (1:M)
  have hGram (a a₁ a₂ : M) (ha : GinibreQuadraticMatrixControl r A a 1 a₁ a₂) :
      GinibreQuadraticMatrixControl r A₁ (a*aᴴ) 1 (a₁+a₁ᴴ) (a₂ᴴ+a₁*a₁ᴴ+a₂) := by
    simpa only [Matrix.conjTranspose_one,one_mul,mul_one,add_comm a₁ᴴ a₁] using
      ha.mul ha.conjTranspose hr hr₁
  have hG : GinibreQuadraticMatrixControl r A₁ G 1 H H' := hGram h v V hh
  have hG' : GinibreQuadraticMatrixControl r A₁ Gᴴ 1 H H' := by
    rwa [show Gᴴ=G from by unfold G; rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]]
  have hWeight : GinibreQuadraticMatrixControl r A₂ (ginibreLocalSpecialWeight g h) 1 B₁ B₂ := by
    have h := (((hGram g u U hg).add hOne).add hG).smul (1/3)
    have h₁ : (1/3:ℂ) • ((1:M)+1+1)=1 := by
      have h₃ : (1:M)+1+1=(3:ℂ) • (1:M) := by
        rw [show (3:ℂ)=1+1+1 by norm_num,add_smul,add_smul,one_smul]
      rw [h₃,smul_smul]
      norm_num
    rw [show ‖(1/3:ℂ)‖*(A₁+1+A₁)=A₂ by unfold A₂; rw [norm_div]; norm_num; ring] at h
    simpa only [ginibreLocalSpecialWeight,ginibreTripleWeight,G,h₁,B₁,B₂,add_zero] using h
  have hW : GinibreQuadraticMatrixControl r A₃ W 1 N N' := hWeight.inv_one hr hr₁ hr₂
  have hAS : A≤S := le_add_of_nonneg_right hA₁.le
  have hGS : A₁≤S := le_add_of_nonneg_left hA.le
  have hTr (a a₁ a₂ b b₁ b₂ : M)
      (ha : GinibreQuadraticMatrixControl r S a 1 a₁ a₂)
      (hb : GinibreQuadraticMatrixControl r S b 1 b₁ b₂) :
      GinibreQuadraticMatrixControl r D (a*W*b) 1 (a₁+N+b₁)
        (a₂+a₁*N+N'+(a₁+N)*b₁+b₂) := by
    have h := (ha.mul hW hr hr₁).mul hb hr hr₁
    simp only [one_mul,mul_one] at h
    rw [show N+a₁=a₁+N by abel,show b₁+(a₁+N)=a₁+N+b₁ by abel,
      show b₂+(a₁+N)*b₁+(N'+a₁*N+a₂)=a₂+a₁*N+N'+(a₁+N)*b₁+b₂ by abel,
      show 10*(10*S*A₃)*S=D by unfold D; ring] at h
    exact h
  have hg' : GinibreQuadraticMatrixControl r S gᴴ 1 uᴴ Uᴴ := by
    simpa only [Matrix.conjTranspose_one] using (hg.conjTranspose).weaken hr hAS
  have T₁ := hTr gᴴ uᴴ Uᴴ g u U hg' (hg.weaken hr hAS)
  have T₂ := hTr gᴴ uᴴ Uᴴ G H H' hg' (hG.weaken hr hGS)
  have T₃ := hTr Gᴴ H H' g u U (hG'.weaken hr hGS) (hg.weaken hr hAS)
  have T₄ := hTr Gᴴ H H' G H H' (hG'.weaken hr hGS) (hG.weaken hr hGS)
  have hBlocks := ginibreLocalSpecialEdgeCovariance_eq_blocks g h
  change K=Matrix.fromBlocks ((1/3:ℂ) • (1:M)-(1/9:ℂ) • (gᴴ*W*g))
    ((1/9:ℂ) • (gᴴ*W*G)) ((1/9:ℂ) • (Gᴴ*W*g))
    ((1/3:ℂ) • G-(1/9:ℂ) • (Gᴴ*W*G)) at hBlocks
  have hFlat : (1/3:ℂ) • (1:M)-(1/9:ℂ) • (1:M)=(2/9:ℂ) • (1:M) := by rw [← sub_smul]; norm_num
  simp only [hBlocks,L,Q,crossoverCenterPositiveCovarianceLinear,crossoverCenterPositiveCovarianceQuadratic,
    Matrix.toBlocks_fromBlocks₁₁,Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h := (hOne.smul (1/3)).sub (T₁.smul (1/9))
    simp only [smul_zero,zero_sub,hFlat] at h
    exact h.weaken (D:=C) hr (by unfold C; norm_num [norm_div]; linarith)
  · exact (T₂.smul (1/9)).weaken (D:=C) hr (by unfold C; norm_num [norm_div]; linarith)
  · exact (T₃.smul (1/9)).weaken (D:=C) hr (by unfold C; norm_num [norm_div]; linarith)
  · have h := (hG.smul (1/3)).sub (T₄.smul (1/9))
    rw [hFlat] at h
    exact h.weaken (D:=C) hr (by unfold C; norm_num [norm_div]; linarith)

  · have h := (hW.mul hg hr hr₁).smul (1/3)
    have hC : ‖(1/3:ℂ)‖*(10*A₃*A)≤C := by
      have h₁ : ‖(1/3:ℂ)‖≤1 := by norm_num [norm_div]
      have h₂ := mul_le_mul_of_nonneg_left hAS (show 0≤10*A₃ by positivity)
      exact (mul_le_of_le_one_left (by positivity) h₁).trans (h₂.trans (by unfold C; linarith [hD.le,hA₁.le]))
    simp only [one_mul,mul_one] at h
    have hL : u+N=N+u := add_comm _ _
    have hQ : U+N*u+N'=N'+N*u+U := by abel
    rw [hL,hQ] at h
    exact h.weaken hr hC
  · have h := (hW.mul hG hr hr₁).smul (-1/3)
    have hC : ‖(-1/3:ℂ)‖*(10*A₃*A₁)≤C := by
      have h₁ : ‖(-1/3:ℂ)‖≤1 := by norm_num [norm_div]
      have h₂ := mul_le_mul_of_nonneg_left hGS (show 0≤10*A₃ by positivity)
      exact (mul_le_of_le_one_left (by positivity) h₁).trans (h₂.trans (by unfold C; linarith [hD.le,hA₁.le]))
    simp only [one_mul,mul_one] at h
    have hL : H+N=N+H := add_comm _ _
    have hQ : H'+N*H+N'=N'+N*H+H' := by abel
    rw [hL,hQ] at h
    exact h.weaken hr hC

theorem exists_ginibreLocalSpecialEdgeCovariance_control (A : ℝ) (hA : 0<A) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧
      ∀ (g h u U v V : M) {r : ℝ}, 0≤r → r≤δ →
      GinibreQuadraticMatrixControl r A g 1 u U → GinibreQuadraticMatrixControl r A h 1 v V →
      let K := ginibreLocalSpecialEdgeCovariance g h
      let L := crossoverCenterPositiveCovarianceLinear u v
      let Q := crossoverCenterPositiveCovarianceQuadratic u U v V
      GinibreQuadraticMatrixControl r C K.toBlocks₁₁ ((2/9:ℂ) • (1:M)) L.toBlocks₁₁ Q.toBlocks₁₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₁₂ ((1/9:ℂ) • (1:M)) L.toBlocks₁₂ Q.toBlocks₁₂ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₁ ((1/9:ℂ) • (1:M)) L.toBlocks₂₁ Q.toBlocks₂₁ ∧
      GinibreQuadraticMatrixControl r C K.toBlocks₂₂ ((2/9:ℂ) • (1:M)) L.toBlocks₂₂ Q.toBlocks₂₂ := by
  obtain ⟨C,δ,hC,hδ,H⟩ := exists_ginibreLocalSpecialCoefficients_quadratic_control (F:=F) A hA
  refine ⟨C,δ,hC,hδ,?_⟩
  intro g h u U v V r hr hs hg hh
  obtain ⟨h11,h12,h21,h22,_,_⟩ := H g h u U v V hr hs hg hh
  exact ⟨h11,h12,h21,h22⟩

end NHBandPoisson
