module

public import NHBandPoisson.PhasePolynomialLp

/-! Multiplication by a unimodular function is unitary on complex L². -/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace NHBandPoisson

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem memLp_phaseMul {φ : α → ℂ} (hφ : AEStronglyMeasurable φ μ)
    (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1) (f : Lp ℂ 2 μ) :
    MemLp (fun x ↦ φ x*f x) 2 μ := by
  refine (Lp.memLp f).norm.mono' (hφ.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hUnit] with x hx
  rw [norm_mul,hx,one_mul]

noncomputable def phaseMulLinear {φ : α → ℂ} (hφ : AEStronglyMeasurable φ μ)
    (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_phaseMul hφ hUnit f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_phaseMul hφ hUnit (f+g)).coeFn_toLp,
      (memLp_phaseMul hφ hUnit f).coeFn_toLp,(memLp_phaseMul hφ hUnit g).coeFn_toLp,
      Lp.coeFn_add f g,Lp.coeFn_add ((memLp_phaseMul hφ hUnit f).toLp _)
        ((memLp_phaseMul hφ hUnit g).toLp _)] with x hMain hf hg hAdd hs
    rw [hMain,hs,Pi.add_apply,hf,hg,hAdd,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseMul hφ hUnit (c • f)).coeFn_toLp,
      (memLp_phaseMul hφ hUnit f).coeFn_toLp,Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_phaseMul hφ hUnit f).toLp _)] with x hMain hf hS hs
    simp only [RingHom.id_apply]
    rw [hMain,hs,Pi.smul_apply,hf,hS,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

theorem phaseMulLinear_ae {φ : α → ℂ} (hφ : AEStronglyMeasurable φ μ)
    (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1) (f : Lp ℂ 2 μ) :
    ⇑(phaseMulLinear hφ hUnit f) =ᵐ[μ] fun x ↦ φ x*f x :=
  (memLp_phaseMul hφ hUnit f).coeFn_toLp

noncomputable def phaseMulIsometry {φ : α → ℂ} (hφ : AEStronglyMeasurable φ μ)
    (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap := phaseMulLinear hφ hUnit
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq_norm_L2_eq_integral_norm_sq,sq_norm_L2_eq_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [phaseMulLinear_ae hφ hUnit f,hUnit] with x hx hNorm
    change ‖phaseMulLinear hφ hUnit f x‖^2=‖f x‖^2
    rw [hx,norm_mul,hNorm,one_mul]

theorem phaseMulLinear_conj_inverse {φ : α → ℂ}
    (hφ : AEStronglyMeasurable φ μ) (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1)
    (hConj : AEStronglyMeasurable (fun x ↦ conj (φ x)) μ)
    (hUnitConj : ∀ᵐ x ∂μ, ‖conj (φ x)‖=1) (f : Lp ℂ 2 μ) :
    phaseMulLinear hφ hUnit (phaseMulLinear hConj hUnitConj f)=f := by
  apply Lp.ext
  filter_upwards [phaseMulLinear_ae hφ hUnit (phaseMulLinear hConj hUnitConj f),
    phaseMulLinear_ae hConj hUnitConj f,hUnit] with x hx hy hN
  rw [hx,hy,← mul_assoc,Complex.mul_conj,← Complex.sq_norm,hN,one_pow,Complex.ofReal_one,one_mul]

noncomputable def phaseMulUnitary {φ : α → ℂ} (hφ : AEStronglyMeasurable φ μ)
    (hUnit : ∀ᵐ x ∂μ, ‖φ x‖=1) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (phaseMulIsometry hφ hUnit) (by
    have hc : AEStronglyMeasurable (fun x ↦ conj (φ x)) μ :=
      Complex.continuous_conj.comp_aestronglyMeasurable hφ
    have hcu : ∀ᵐ x ∂μ, ‖conj (φ x)‖=1 := by
      simpa only [Complex.norm_conj] using hUnit
    intro f
    exact ⟨phaseMulLinear hc hcu f,phaseMulLinear_conj_inverse hφ hUnit hc hcu f⟩)

noncomputable def phaseAngleMulUnitary (a : ℝ) :
    Lp ℂ 2 (phaseAngleLaw a) ≃ₗᵢ[ℂ] Lp ℂ 2 (phaseAngleLaw a) :=
  phaseMulUnitary continuous_phaseAtAngle.aestronglyMeasurable (ae_of_all _ norm_phaseAtAngle)

end NHBandPoisson
