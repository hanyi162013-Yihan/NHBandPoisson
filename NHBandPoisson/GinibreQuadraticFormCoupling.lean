module

public import NHBandPoisson.GinibreIndependentGaussianBlockCoupling
public import NHBandPoisson.GinibreGaussianHermitianTails

/-! Comparing a block-Haar eigenvector with a Gaussian vector reduces
Hermitian quadratic-form discrepancies to block-mass deviations. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def ginibreHermitianForm (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) : ℝ :=
  (⟪v,Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A v⟫_ℂ).re

theorem continuous_ginibreHermitianForm (A : Matrix I I ℂ) : Continuous (ginibreHermitianForm A) :=
  Complex.continuous_re.comp (continuous_id.inner (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A).continuous)

theorem ginibreHermitianForm_toLp (A : Matrix I I ℂ) (x : I→ℂ) :
    ginibreHermitianForm A (WithLp.toLp 2 x)=(star x ⬝ᵥ (A *ᵥ x)).re := by
  rw [ginibreHermitianForm,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]

theorem ginibreHermitianForm_normalizedGaussian_sub_trace
    [Nonempty I] (A : Matrix I I ℂ) (x : I→ℂ) :
    let N := (Fintype.card I:ℝ)
    let w := ((Real.sqrt N)⁻¹:ℝ) • (WithLp.toLp 2 x:EuclideanSpace ℂ I)
    ginibreHermitianForm A w-A.trace.re/N=ginibreCenteredHermitianQuadratic A x/N := by
  intro N w
  have hN : 0<N := by unfold N; exact_mod_cast Fintype.card_pos
  let c := (Real.sqrt N)⁻¹
  let v : EuclideanSpace ℂ I := WithLp.toLp 2 x
  have hc : c^2=N⁻¹ := by rw [show c=(Real.sqrt N)⁻¹ from rfl, inv_pow,Real.sq_sqrt hN.le]
  have hv : ginibreHermitianForm A v=(star x ⬝ᵥ (A *ᵥ x)).re := ginibreHermitianForm_toLp A x
  have hScale : ginibreHermitianForm A w=c^2*ginibreHermitianForm A v := by
    change (⟪c • v,Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A (c • v)⟫_ℂ).re=c^2*(⟪v,Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A v⟫_ℂ).re
    rw [ContinuousLinearMap.map_smul_of_tower,← algebraMap_smul ℂ c v,
      ← algebraMap_smul ℂ c (Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A v)]
    simp only [RCLike.algebraMap_eq_ofReal,inner_smul_real_left,inner_smul_real_right,
      Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hScale,hc,hv,ginibreCenteredHermitianQuadratic]
  ring

set_option maxHeartbeats 5400000 in
theorem abs_ginibreHermitianForm_block_comparison_le
    {W L : ℕ} (hL : 0<L) (A : Matrix (Fin L×Fin W) (Fin L×Fin W) ℂ) (hA : ‖A‖≤1)
    (m n : Fin L→ℝ) (hm : ∀ i,0≤m i) (hm₁ : ∑ i,m i=1)
    (u : Fin L→Fin W→ℂ) (hu : ∀ i,directionLengthSq (u i)=1)
    (c : ℝ) {ε : ℝ} (hε : 0≤ε) (hMass : ∀ i,|(L:ℝ)*m i-1|≤ε) :
    let v := ginibreVectorOfBlockMass m u
    let w := ginibreVectorOfBlockMass n u
    let b := ginibreVectorOfBlockMass (fun _ ↦ (L:ℝ)⁻¹) u
    let D := ε+‖w-b‖
    |ginibreHermitianForm A v-c|≤|ginibreHermitianForm A w-c|+(2+D)*D := by
  intro v w b D
  have hn : ‖v‖=1 := by
    have h : ‖v‖^2=1 := (norm_sq_ginibreVectorOfBlockMass m hm u hu).trans hm₁
    nlinarith only [h,norm_nonneg v]
  have hvb : ‖v-b‖≤ε := norm_ginibreVectorOfBlockMass_sub_uniform_le hL m hm u hu hε hMass
  have hDist : ‖v-w‖≤D := by
    calc
      _ = ‖(v-b)+(b-w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v-b‖+‖b-w‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev b w]; exact add_le_add hvb le_rfl
  have hw : ‖w‖≤1+D := by
    calc
      _ = ‖(w-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-v‖+‖v‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_sub_rev w v,hn,add_comm 1]; exact add_le_add hDist le_rfl
  have hLin : ‖Matrix.toEuclideanCLM (n:=Fin L×Fin W) (𝕜:=ℂ) A‖≤1 := (Matrix.l2_opNorm_toEuclideanCLM A).le.trans hA
  have hQuad : |ginibreHermitianForm A v-ginibreHermitianForm A w|≤(2+D)*D := by
    calc
      _ = |(⟪v,Matrix.toEuclideanCLM (n:=Fin L×Fin W) (𝕜:=ℂ) A v⟫_ℂ-⟪w,Matrix.toEuclideanCLM (n:=Fin L×Fin W) (𝕜:=ℂ) A w⟫_ℂ).re| := rfl
      _ ≤ ‖⟪v,Matrix.toEuclideanCLM (n:=Fin L×Fin W) (𝕜:=ℂ) A v⟫_ℂ-⟪w,Matrix.toEuclideanCLM (n:=Fin L×Fin W) (𝕜:=ℂ) A w⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ (‖v‖+‖w‖)*‖v-w‖ := norm_sub_quadraticForm_le_of_contraction hLin v w
      _ ≤ _ := mul_le_mul (by rw [hn]; linarith only [hw]) hDist (norm_nonneg _)
        (by linarith only [hε,norm_nonneg (w-b)] : 0≤2+D)
  have h := abs_add_le (ginibreHermitianForm A v-ginibreHermitianForm A w) (ginibreHermitianForm A w-c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (by simpa only [add_comm] using add_le_add hQuad (le_refl |ginibreHermitianForm A w-c|))

end NHBandPoisson
