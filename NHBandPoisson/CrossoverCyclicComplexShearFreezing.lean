module

public import NHBandPoisson.CrossoverGaussianBlockPrefix
public import NHBandPoisson.CrossoverFrameShearRowPath
public import NHBandPoisson.GinibreFrameCyclicRowBounds

/-! The fourth-moment freezing estimate for the actual cyclic proper
complex driver, before conditioning the terminal row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Kronecker ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "I[" k "]" => Fin k
local notation "J[" n "]" => Fin (n+1)
local notation "M[" k "]" => Matrix I[k] I[k] ℂ
local notation "U[" k "]" => (I[k]×Fin 2)
local notation "E[" k "," n "]" => EuclideanSpace ℝ (J[n]×U[k])

def crossoverCyclicProperComplexDriverCovariance (k n : ℕ) (q W : ℝ) :
    Matrix (J[n]×U[k]) (J[n]×U[k]) ℝ :=
  let e := (Equiv.prodAssoc (J[n]) (I[k]) (Fin 2)).symm
  let K := ginibreCyclicComplexRowCovariance n q W
  (gaussianProperComplexRealCovariance (K ⊗ₖ (1:M[k]))).submatrix e e

theorem crossoverCyclicProperComplexDriver_covariance_bounds (k n : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) :
    let b := 3/(2*min (2/3:ℝ) (2*δ)*W)
    let S := crossoverCyclicProperComplexDriverCovariance k n q W
    S.PosSemidef ∧ (b • 1-S).PosSemidef := by
  intro b T
  let e := (Equiv.prodAssoc (J[n]) (I[k]) (Fin 2)).symm
  let K := ginibreCyclicComplexRowCovariance n q W
  let S := K ⊗ₖ (1:M[k])
  let R := gaussianProperComplexRealCovariance S
  let c := 3/(min (2/3:ℝ) (2*δ)*W)
  obtain ⟨hK,_,hHi⟩ := ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n
  change ((c:ℂ) • 1-K).PosSemidef at hHi
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have hKr : (((c:ℂ) • 1-K) ⊗ₖ (1:M[k])) = (c:ℂ) • 1-S := by
    unfold S
    rw [← Matrix.one_kronecker_one]
    ext i j
    simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hR : ((c/2:ℝ) • 1-R).PosSemidef :=
    gaussianProperComplexRealCovariance_bound (hKr ▸ hHi.kronecker Matrix.PosSemidef.one)
  have hb : c/2=b := by
    unfold b c
    have hMin : 0<min (2/3:ℝ) (2*δ) := by positivity
    field_simp
  rw [hb] at hR
  refine ⟨(posSemidef_gaussianProperComplexRealCovariance hS.posSemidef).submatrix e,?_⟩
  have hMap : (b • (1:Matrix ((J[n]×I[k])×Fin 2) ((J[n]×I[k])×Fin 2) ℝ)-R).submatrix e e =
      b • 1-T := by
    ext i j
    have he := congrFun (congrFun (Matrix.submatrix_one_equiv (α:=ℝ) e) i) j
    exact congrArg (fun r : ℝ ↦ b*r-T i j) he
  exact hMap ▸ hR.submatrix e

theorem map_crossoverCyclicProperComplexDriver (k n : ℕ)
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hBulk : q≤1-δ) (hW : 0<W) :
    let K := ginibreCyclicComplexRowCovariance n q W
    let S := K ⊗ₖ (1:M[k])
    let e := (Equiv.prodAssoc (J[n]) (I[k]) (Fin 2)).symm
    (gaussianProperComplex S).map (euclideanCoordinateReadout e)=
      multivariateGaussian 0 (crossoverCyclicProperComplexDriverCovariance k n q W) := by
  intro K S e
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hS : S.PosDef := hK.kronecker Matrix.PosDef.one
  have h := (measurePreserving_euclideanCoordinateReadout_multivariateGaussian e 0
    (posSemidef_gaussianProperComplexRealCovariance hS.posSemidef)).map_eq
  rwa [map_zero] at h

private theorem abs_gaussianComplexMatrixRealification_conjTranspose_sub_le {k : ℕ}
    (A B : M[k]) {ε : ℝ} (h : ∀ i j,‖A i j-B i j‖≤ε) (i j : U[k]) :
    |gaussianComplexMatrixRealification Aᴴ i j-gaussianComplexMatrixRealification Bᴴ i j|≤ε := by
  have hC : ‖(Aᴴ-Bᴴ) i.1 j.1‖≤ε := by
    rw [← Matrix.conjTranspose_sub,Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj]
    exact h _ _
  rw [← Matrix.sub_apply,← gaussianComplexMatrixRealification_sub]
  unfold gaussianComplexMatrixRealification
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans hC
  · rw [abs_neg]
    exact (Complex.abs_im_le_norm _).trans hC
  · exact (Complex.abs_im_le_norm _).trans hC

set_option maxHeartbeats 7700000 in
theorem exists_crossoverCyclicComplexShear_freezing_fourth (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ {n : ℕ} {q W : ℝ},0≤q → q≤1-δ → 0<W →
      ∀ (b c : Ω→J[n]→M[k]),Measurable b → Measurable c →
      ∀ {ε : ℝ},0<ε → (∀ᵐ x ∂μ,∀ i a j,‖b x i a j-c x i a j‖≤ε) →
      let ν := multivariateGaussian (0:E[k,n]) (crossoverCyclicProperComplexDriverCovariance k n q W)
      let B (u : Ω) (i : J[n]) := gaussianComplexMatrixRealification (b u i)ᴴ
      let A (u : Ω) (i : J[n]) := gaussianComplexMatrixRealification (c u i)ᴴ
      let F (x : Ω×E[k,n]) :=
        ‖crossoverGaussianBlockPrefixPath (B x.1) x.2-
          crossoverGaussianBlockPrefixPath (A x.1) x.2‖^4
      Integrable F (μ.prod ν) ∧ (∫ x,F x ∂μ.prod ν)≤C*(ε*Real.sqrt ((n+1:ℝ)/W))^4 := by
  obtain ⟨K,hK,H⟩ := exists_crossoverGaussianBlockPrefixPath_freezing_fourth U[k] U[k]
  let c₀ := 3/(2*min (2/3:ℝ) (2*δ))
  have hc₀ : 0<c₀ := by unfold c₀; positivity
  refine ⟨K*c₀^2,by positivity,?_⟩
  intro Ω _ μ _ n q W hq hBulk hW b c hb hc ε hε hDiff ν B A F
  let v := (c₀/W).toNNReal
  let σ := Real.sqrt c₀*(ε*Real.sqrt ((n+1:ℝ)/W))
  have hσ : 0<σ := by unfold σ; positivity
  have hv : (v:ℝ)=c₀/W := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hS,hD⟩ := crossoverCyclicProperComplexDriver_covariance_bounds k n hq hδ hBulk hW
  have hvD : (v:ℝ)=3/(2*min (2/3:ℝ) (2*δ)*W) := by
    rw [hv,div_div]
  rw [← hvD] at hD
  have hScale : (v:ℝ)*ε^2*((n+1:ℕ):ℝ)≤σ^2 := by
    rw [hv]
    unfold σ
    rw [Nat.cast_succ,mul_pow,mul_pow,Real.sq_sqrt hc₀.le,Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have hReal (f : Ω→J[n]→M[k]) (hf : Measurable f) :
      Measurable (fun x i ↦ gaussianComplexMatrixRealification (f x i)ᴴ) := by
    apply measurable_pi_iff.mpr
    intro j
    apply continuous_gaussianComplexMatrixRealification.measurable.comp
    exact continuous_id.matrix_conjTranspose.measurable.comp ((measurable_pi_apply j).comp hf)
  have hWeights : ∀ᵐ x ∂μ,∀ i a j,|B x i a j-A x i a j|≤ε := by
    filter_upwards [hDiff] with x hx i a j
    exact abs_gaussianComplexMatrixRealification_conjTranspose_sub_le _ _ (hx i) a j
  have hResult := H μ hS hD B A (hReal b hb) (hReal c hc) hε.le hσ hScale hWeights
  refine ⟨hResult.1,hResult.2.trans_eq ?_⟩
  unfold σ
  rw [mul_pow,show (4:ℕ)=2*2 by norm_num,pow_mul (Real.sqrt c₀),Real.sq_sqrt hc₀.le,mul_assoc]

end NHBandPoisson
