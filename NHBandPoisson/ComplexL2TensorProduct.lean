module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! The algebraic tensor product of complex (L^2) spaces maps
isometrically into (L^2) of the product measure. -/

@[expose] public section

open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate

namespace NHBandPoisson

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

theorem memLp_complex_product (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : α × β ↦ f p.1*g p.2) 2 (μ.prod ν) := by
  have hf := Lp.aestronglyMeasurable f
  have hg := Lp.aestronglyMeasurable g
  have hMeas : AEStronglyMeasurable (fun p : α × β ↦ f p.1*g p.2) (μ.prod ν) :=
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  apply (memLp_two_iff_integrable_sq_norm hMeas).2
  have hfI := (memLp_two_iff_integrable_sq_norm hf).1 (Lp.memLp f)
  have hgI := (memLp_two_iff_integrable_sq_norm hg).1 (Lp.memLp g)
  simpa only [norm_mul,mul_pow,smul_eq_mul] using hfI.smul_prod hgI

noncomputable def complexL2PureProduct (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_complex_product f g).toLp _

theorem complexL2PureProduct_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(complexL2PureProduct f g) =ᵐ[μ.prod ν] fun p : α × β ↦ f p.1*g p.2 :=
  (memLp_complex_product f g).coeFn_toLp

noncomputable def complexL2ProductBilinear (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun f :=
    { toFun := complexL2PureProduct f
      map_add' g h := by
        apply Lp.ext
        filter_upwards [complexL2PureProduct_ae f (g+h),complexL2PureProduct_ae f g,
          complexL2PureProduct_ae f h,Lp.coeFn_add (complexL2PureProduct f g) (complexL2PureProduct f h),
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add g h)]
          with p hmain hg hh hadd hgh
        simp only [Function.comp_apply] at hgh
        rw [hmain,hadd,Pi.add_apply,hg,hh,hgh,Pi.add_apply,mul_add]
      map_smul' c g := by
        apply Lp.ext
        filter_upwards [complexL2PureProduct_ae f (c • g),complexL2PureProduct_ae f g,
          Lp.coeFn_smul c (complexL2PureProduct f g),
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c g)]
          with p hmain hg hsmall hcg
        simp only [Function.comp_apply] at hcg
        simp only [RingHom.id_apply]
        rw [hmain,hsmall,Pi.smul_apply,hg,hcg,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        ring }
  map_add' f h := by
    ext g : 1
    apply Lp.ext
    filter_upwards [complexL2PureProduct_ae (f+h) g,complexL2PureProduct_ae f g,
      complexL2PureProduct_ae h g,Lp.coeFn_add (complexL2PureProduct f g) (complexL2PureProduct h g),
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_add f h)]
      with p hmain hf hh hadd hfh
    simp only [Function.comp_apply] at hfh
    change complexL2PureProduct (f+h) g p=_
    rw [hmain]
    change _= (⇑(complexL2PureProduct f g+complexL2PureProduct h g) : α × β → ℂ) p
    rw [hadd,Pi.add_apply,hf,hh,hfh,Pi.add_apply,add_mul]
  map_smul' c f := by
    ext g : 1
    apply Lp.ext
    filter_upwards [complexL2PureProduct_ae (c • f) g,complexL2PureProduct_ae f g,
      Lp.coeFn_smul c (complexL2PureProduct f g),
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp (Lp.coeFn_smul c f)]
      with p hmain hf hs hcf
    simp only [Function.comp_apply] at hcf
    change complexL2PureProduct (c • f) g p=_
    rw [hmain]
    change _= (⇑(c • complexL2PureProduct f g) : α × β → ℂ) p
    rw [hs,Pi.smul_apply,hf,hcf,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

noncomputable def complexL2TensorToProduct (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    (Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  TensorProduct.lift (complexL2ProductBilinear μ ν)

theorem inner_complexL2PureProduct (f h : Lp ℂ 2 μ) (g k : Lp ℂ 2 ν) :
    ⟪complexL2PureProduct f g,complexL2PureProduct h k⟫_ℂ=⟪f,h⟫_ℂ*⟪g,k⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [complexL2PureProduct_ae f g,complexL2PureProduct_ae h k]
    with p h₁ h₂
  change ⟪complexL2PureProduct f g p,complexL2PureProduct h k p⟫_ℂ=
    ⟪f p.1,h p.1⟫_ℂ*⟪g p.2,k p.2⟫_ℂ
  rw [h₁,h₂]
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem inner_complexL2TensorToProduct
    (x y : Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) :
    ⟪complexL2TensorToProduct μ ν x,complexL2TensorToProduct μ ν y⟫_ℂ=⟪x,y⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul h k =>
      rw [TensorProduct.inner_tmul]
      exact inner_complexL2PureProduct f h g k
    | add y y' hy hy' => simp only [map_add,inner_add_right,hy,hy']
  | add x x' hx hx' => simp only [map_add,inner_add_left,hx,hx']

noncomputable def complexL2TensorIsometry (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] :
    (Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod ν) :=
  (complexL2TensorToProduct μ ν).isometryOfInner inner_complexL2TensorToProduct

theorem complexL2TensorIsometry_tmul_ae (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    ⇑(complexL2TensorIsometry μ ν (f ⊗ₜ[ℂ] g)) =ᵐ[μ.prod ν]
      fun p : α × β ↦ f p.1*g p.2 :=
  complexL2PureProduct_ae f g

end NHBandPoisson
