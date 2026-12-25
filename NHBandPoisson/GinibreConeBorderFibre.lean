module

public import NHBandPoisson.GinibreHermitianBorder
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! The one-row cone Jacobian in a complex column and a logarithmic pivot. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix Set
open scoped ComplexOrder ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k
local notation "Y" => HermitianMatrixCoordinates (k+1)
local notation "V" => (I → ℂ)

private theorem lintegral_comp_realExp_add (f : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ u in Ioi s, f u) =
      ∫⁻ a : ℝ, ENNReal.ofReal (Real.exp a)*f (Real.exp a+s) := by
  let g (a : ℝ) := Real.exp a+s
  have hIm : g '' (univ : Set ℝ)=Ioi s := by
    ext u
    constructor
    · rintro ⟨a,_,rfl⟩
      exact (lt_add_iff_pos_left s).mpr (Real.exp_pos _)
    · intro hu
      have hp : 0<u-s := sub_pos.mpr hu
      exact ⟨Real.log (u-s),mem_univ _,by rw [show g (Real.log (u-s))=Real.exp (Real.log (u-s))+s by rfl,
        Real.exp_log hp,sub_add_cancel]⟩
  have hDer (a : ℝ) (_ : a ∈ (univ : Set ℝ)) :
      HasDerivWithinAt g (Real.exp a) univ a := ((Real.hasDerivAt_exp a).add_const s).hasDerivWithinAt
  have hInj : InjOn g univ := fun a _ b _ hab ↦
    Real.exp_injective (add_right_cancel (show Real.exp a+s=Real.exp b+s from hab))
  rw [← hIm,lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hDer hInj,
    Measure.restrict_univ]
  simp [g,abs_of_pos (Real.exp_pos _)]

private theorem lintegral_matrix_mulVec_eq {C : M} (hC : C.PosDef) {f : V → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ w : V, f w) =
      ENNReal.ofReal (C.det.re^2)*∫⁻ z : V, f (C *ᵥ z) := by
  let L := C.toLin'.restrictScalars ℝ
  let c := ENNReal.ofReal (C.det.re^2)
  have hP := Complex.pos_iff.mp hC.det_pos
  have hD : L.det=C.det.re^2 := by
    rw [LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_eq]
    simp [Complex.normSq_apply,← hP.2,pow_two]
  have hNZ : L.det≠0 := hD.symm ▸ pow_ne_zero _ hP.1.ne'
  have hL : Measurable L := L.toContinuousLinearMap.continuous.measurable
  have hMap : (volume : Measure V).map L=c⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hNZ,hD,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hP.1)),ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hP.1)]
  have h := lintegral_map (μ:=(volume : Measure V)) hf hL
  rw [hMap,lintegral_smul_measure,smul_eq_mul] at h
  change (∫⁻ w, f w)=c*∫⁻ z, f (L z)
  rw [← h,← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hP.1)).ne' ENNReal.ofReal_ne_top,
    one_mul]

theorem lintegral_ginibreConeBorder_fibre (x : X) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    let e := hermitianLastCoordinateSplitEquiv k
    let G (u : ℝ) (w : V) := hermitianConeWeight (e.symm (u,(w,x)))*f (e.symm (u,(w,x)))
    (∫⁻ w : V, ∫⁻ u : ℝ, G u w) =
      hermitianConeWeight x *
        ∫⁻ z : V, ∫⁻ a : ℝ,
          ENNReal.ofReal ((hermitianMatrixOfCoordinates x).det.re*Real.exp (-(k:ℝ)*a)) *
            f (ginibreHermitianBorderCoordinates x z (Real.exp a)) := by
  classical
  intro e G
  let C := hermitianMatrixOfCoordinates x
  let H (w : V) := ∫⁻ u : ℝ, G u w
  have hG : Measurable (fun p : V × ℝ ↦ G p.2 p.1) := by
    let A (p : V × ℝ) := e.symm (p.2,(p.1,x))
    have hA : Measurable A := e.symm.measurable.comp
      (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    exact ((measurable_hermitianConeWeight _).comp hA).mul (hf.comp hA)
  have hH : Measurable H := hG.lintegral_prod_right'
  by_cases hx : C.PosDef
  · rw [lintegral_matrix_mulVec_eq hx hH]
    have hdet : 0<C.det.re := (Complex.pos_iff.mp hx.det_pos).1
    let D := ENNReal.ofReal (C.det.re^2)
    let s (z : V) := (star z ⬝ᵥ C *ᵥ z).re
    have hD : D≠⊤ := ENNReal.ofReal_ne_top
    have hLocal (z : V) :
        H (C *ᵥ z) = ∫⁻ a : ℝ,
          ENNReal.ofReal (Real.exp a)*
            G (Real.exp a+s z) (C *ᵥ z) := by
      have he (u : ℝ) : e.symm (u,(C *ᵥ z,x))=ginibreHermitianBorderCoordinates x z (u-s z) := by
        unfold ginibreHermitianBorderCoordinates s C e
        rw [sub_add_cancel]
      have hSupp (u : ℝ) (hu : u ∉ Ioi (s z)) : G u (C *ᵥ z)=0 := by
        unfold G
        rw [he,hermitianConeWeight,ite_eq_right]
        · exact zero_mul _
        · rw [(det_posDef_ginibreHermitianBorder hx z (u-s z)).2]
          exact fun h ↦ hu (sub_pos.mp h)
      change (∫⁻ u, G u (C *ᵥ z))=_
      rw [← setLIntegral_eq_of_support_subset (s:=Ioi (s z))
        (f:=fun u ↦ G u (C *ᵥ z)) (fun u hu ↦ by
          by_contra hn
          exact hu (hSupp u hn))]
      exact lintegral_comp_realExp_add _ (s z)
    change D*∫⁻ z, H (C *ᵥ z)=_
    simp_rw [hLocal]
    rw [← lintegral_const_mul' _ _ hD]
    simp_rw [← lintegral_const_mul' _ _ hD]
    have hX : hermitianConeWeight x=ENNReal.ofReal ((C.det.re^k)⁻¹) := by
      unfold hermitianConeWeight
      exact ite_eq_left hx
    have hX' : hermitianConeWeight x≠⊤ := by rw [hX]; exact ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hX']
    simp_rw [← lintegral_const_mul' _ _ hX']
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro a
    have hr : 0<Real.exp a := Real.exp_pos _
    let y := ginibreHermitianBorderCoordinates x z (Real.exp a)
    have hy : (hermitianMatrixOfCoordinates y).PosDef :=
      (det_posDef_ginibreHermitianBorder hx z (Real.exp a)).2.mpr hr
    have hRe : (hermitianMatrixOfCoordinates y).det.re=C.det.re*Real.exp a := by
      rw [(det_posDef_ginibreHermitianBorder hx z (Real.exp a)).1]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,C]
    have hY : hermitianConeWeight y=ENNReal.ofReal (((C.det.re*Real.exp a)^(k+1))⁻¹) := by
      unfold hermitianConeWeight
      rw [ite_eq_left hy,hRe]
    change D*(ENNReal.ofReal (Real.exp a)*(hermitianConeWeight y*f y)) =
      hermitianConeWeight x*(ENNReal.ofReal (C.det.re*Real.exp (-(k:ℝ)*a))*f y)
    have hNum : C.det.re^2*Real.exp a*((C.det.re*Real.exp a)^(k+1))⁻¹ =
        (C.det.re^k)⁻¹*(C.det.re*Real.exp (-(k:ℝ)*a)) := by
      rw [show Real.exp (-(k:ℝ)*a)=(Real.exp a^k)⁻¹ by rw [neg_mul,Real.exp_neg,Real.exp_nat_mul]]
      rw [mul_pow,pow_succ C.det.re,pow_succ (Real.exp a)]
      field_simp
      rw [pow_succ,mul_comm]
    rw [hX,hY]
    dsimp only [D]
    repeat' rw [← mul_assoc]
    repeat' rw [← ENNReal.ofReal_mul (by positivity)]
    rw [hNum]
  · have hWeight : hermitianConeWeight x=0 := by unfold hermitianConeWeight; exact ite_eq_right hx
    have hSupp (u : ℝ) (w : V) : G u w=0 := by
      let y := e.symm (u,(w,x))
      have hBlock := hermitianMatrixOfCoordinates_splitLast x w u
      have hN : ¬(hermitianMatrixOfCoordinates y).PosDef := by
        intro hy
        let e' : I ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv
        have hY := hy.submatrix e'.injective
        change ((hermitianMatrixOfCoordinates y).submatrix e' e').PosDef at hY
        rw [hBlock] at hY
        exact hx (hY.submatrix Sum.inl_injective)
      unfold G hermitianConeWeight
      rw [ite_eq_right hN,zero_mul]
    simp [hSupp,hWeight]

end NHBandPoisson
