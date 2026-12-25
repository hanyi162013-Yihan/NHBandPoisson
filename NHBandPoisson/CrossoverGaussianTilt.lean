module

public import NHBandPoisson.MultivariateGaussianLinearTilt

/-! The Gaussian translation under linear tilting extends to singular
covariances. This allows the bridge endpoints and repeated observation
times in the rank-one Palm calculation. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set Function
open scoped MatrixOrder

namespace NHBandPoisson

theorem map_crossoverTilt_comp_eq_tilted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ} (hg : Measurable g) :
    (μ.tilted (g ∘ f)).map f=(μ.map f).tilted g := by
  ext S hS
  rw [Measure.map_apply hf hS,tilted_apply' _ _ (hf hS),tilted_apply' _ _ hS]
  rw [integral_map (f:=fun y : Y ↦ Real.exp (g y)) hf.aemeasurable
    (Real.continuous_exp.measurable.comp hg).aestronglyMeasurable]
  let c := ∫ x, Real.exp (g (f x)) ∂μ
  let w (y : Y) := ENNReal.ofReal (Real.exp (g y)/c)
  change (∫⁻ x in f ⁻¹' S, w (f x) ∂μ)=(∫⁻ y in S, w y ∂μ.map f)
  exact (setLIntegral_map (f:=w) hS
    (((Real.continuous_exp.measurable.comp hg).div_const c).ennreal_ofReal) hf).symm

theorem multivariateGaussian_zero_tilted_linear_of_posSemidef
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosSemidef) (v : I → ℝ) :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ I) K
    μ.tilted (fun x ↦ v ⬝ᵥ x.ofLp) =
      μ.map (fun x ↦ x + WithLp.toLp 2 (K *ᵥ v)) := by
  intro μ
  let E := EuclideanSpace ℝ I
  let R := CFC.sqrt K
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) R
  let γ := stdGaussian E
  let φ (x : E) := v ⬝ᵥ x.ofLp
  let w := R *ᵥ v
  let ψ (x : E) := w ⬝ᵥ x.ofLp
  have hφ : Measurable φ := by
    have hOf : Measurable (fun x : E ↦ x.ofLp) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).continuous.measurable
    have hD : Measurable (fun x : I → ℝ ↦ v ⬝ᵥ x) := by unfold dotProduct; fun_prop
    exact hD.comp hOf
  have hL : Measurable L := L.continuous.measurable
  have hμ : μ=γ.map L := by
    unfold μ γ multivariateGaussian
    simp only [zero_add]
    rfl
  have hSym : Rᵀ=R :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hSquare : R*R=K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hPull : φ ∘ L=ψ := by
    funext x
    change v ⬝ᵥ (L x).ofLp=(R *ᵥ v) ⬝ᵥ x.ofLp
    rw [show (L x).ofLp=R*ᵥ x.ofLp by simp [L,Matrix.ofLp_toEuclideanCLM],
      ← Matrix.dotProduct_transpose_mulVec,hSym,dotProduct_comm]
  have hShift : L (WithLp.toLp 2 (1 *ᵥ w))=WithLp.toLp 2 (K *ᵥ v) := by
    apply WithLp.ofLp_injective
    change (L (WithLp.toLp 2 (1 *ᵥ w))).ofLp=K *ᵥ v
    rw [show (L (WithLp.toLp 2 (1 *ᵥ w))).ofLp=R *ᵥ (1 *ᵥ w) by
      simp only [L,Matrix.ofLp_toEuclideanCLM],Matrix.one_mulVec]
    unfold w
    rw [Matrix.mulVec_mulVec,hSquare]
  have hStd := multivariateGaussian_zero_tilted_linear (K:=(1:Matrix I I ℝ)) Matrix.PosDef.one w
  dsimp only at hStd
  rw [multivariateGaussian_zero_one] at hStd
  rw [hμ,← map_crossoverTilt_comp_eq_tilted_map γ hL hφ,hPull]
  change (γ.tilted ψ).map L=(γ.map L).map (fun x ↦ x+WithLp.toLp 2 (K *ᵥ v))
  have hAdd₁ : Measurable (fun x : E ↦ x+WithLp.toLp 2 (1 *ᵥ w)) :=
    (continuous_id.add continuous_const).measurable
  have hAdd₂ : Measurable (fun x : E ↦ x+WithLp.toLp 2 (K *ᵥ v)) :=
    (continuous_id.add continuous_const).measurable
  rw [hStd,Measure.map_map hL hAdd₁,Measure.map_map hAdd₂ hL]
  congr 1
  funext x
  change L (x+WithLp.toLp 2 (1 *ᵥ w))=L x+WithLp.toLp 2 (K *ᵥ v)
  rw [map_add,hShift]

end NHBandPoisson
