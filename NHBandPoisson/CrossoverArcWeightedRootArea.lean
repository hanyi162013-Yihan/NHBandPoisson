module

public import NHBandPoisson.AffineHolomorphicRootArea
public import NHBandPoisson.RegularFiberArea

/-! Scalar Kac–Rice with a weight depending jointly on the affine
Gaussian coordinate and the root. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem crossoverArc_holomorphic_weighted_fiber_area {f : ℂ→ℂ} {S : Set ℂ}
    (hS : MeasurableSet S) (hF : ∀ z∈S,AnalyticAt ℂ f z) (hD : ∀ z∈S,deriv f z≠0)
    (g : ℂ→ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun w ↦ ∑' z : {z : ℂ | z∈S ∧ f z=w},g z) ∧
      (∫⁻ w,∑' z : {z : ℂ | z∈S ∧ f z=w},g z)=
        ∫⁻ z in S,ENNReal.ofReal (‖deriv f z‖^2)*g z := by
  let D (z : ℂ) := (deriv f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hDerivative (z : ℂ) (hz : z∈S) : HasStrictFDerivAt f (D z) z := by
    convert ((hF z hz).hasStrictDerivAt.hasStrictFDerivAt).restrictScalars ℝ using 1
    ext y
    change deriv f z*y=y*deriv f z
    exact mul_comm _ _
  have hDet (z : ℂ) : (D z).det=‖deriv f z‖^2 := by
    change LinearMap.det ((deriv f z • LinearMap.id : ℂ→ₗ[ℂ] ℂ).restrictScalars ℝ)=_
    rw [LinearMap.det_restrictScalars,LinearMap.det_smul,Module.finrank_self,pow_one,
      LinearMap.det_id,mul_one,Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  obtain ⟨hM,hArea⟩ := regular_fiber_area volume hS hDerivative
    (fun z hz ↦ by rw [hDet]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hD z hz))) g hg
  simp only [hDet,abs_of_nonneg (sq_nonneg ‖deriv f _‖)] at hArea
  exact ⟨hM,hArea⟩

theorem crossoverArc_weighted_affine_holomorphic_root_area {a b : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ a univ) (hb : AnalyticOnNhd ℂ b univ)
    {U : Set ℂ} (hU : MeasurableSet U) (g : ℂ × ℂ→ℝ≥0∞) (hg : Measurable g) :
    let T (z : ℂ) := -b z/a z
    let R (d : ℂ) := {z : ℂ | z∈U ∧ a z≠0 ∧ d*a z+b z=0 ∧ d*deriv a z+deriv b z≠0}
    Measurable (fun d ↦ ∑' z : R d,g (d,z)) ∧
      (∫⁻ d,∑' z : R d,g (d,z))=
        ∫⁻ z in U ∩ {z | a z≠0},
          ENNReal.ofReal (‖(T z*deriv a z+deriv b z)/a z‖^2)*g (T z,z) := by
  intro T R
  let V := U ∩ {z | a z≠0}
  let S := V ∩ {z | deriv T z≠0}
  have haC := (continuousOn_univ.mp ha.continuousOn).measurable
  have hbC := (continuousOn_univ.mp hb.continuousOn).measurable
  have hT : Measurable T := hbC.neg.div haC
  have hV : MeasurableSet V := hU.inter (measurableSet_eq_fun haC measurable_const).compl
  have hS : MeasurableSet S := hV.inter (measurableSet_eq_fun (measurable_deriv T) measurable_const).compl
  have hA (z : ℂ) (hz : z∈V) : AnalyticAt ℂ T z :=
    (hb z (mem_univ _)).neg.div (ha z (mem_univ _)) hz.2
  have hDer (z : ℂ) (hz : z∈V) : deriv T z=-((T z*deriv a z+deriv b z)/a z) := by
    have h := ((hb z (mem_univ _)).differentiableAt.hasDerivAt.neg.div
      (ha z (mem_univ _)).differentiableAt.hasDerivAt hz.2).deriv
    change deriv T z=(-deriv b z*a z-(-b z)*deriv a z)/a z^2 at h
    rw [h]
    unfold T
    have ha₀ : a z≠0 := hz.2
    field_simp [ha₀]
    <;> ring
  have hR (d : ℂ) : R d={z | z∈S ∧ T z=d} := by
    ext z
    constructor
    · rintro ⟨hz,ha₀,hRoot,hSimple⟩
      have hEq : T z=d := (div_eq_iff ha₀).mpr (by linear_combination -hRoot)
      refine ⟨⟨⟨hz,ha₀⟩,?_⟩,hEq⟩
      change deriv T z≠0
      rw [hDer z ⟨hz,ha₀⟩,hEq]
      exact neg_ne_zero.mpr (div_ne_zero hSimple ha₀)
    · rintro ⟨⟨⟨hz,ha₀⟩,hSimple⟩,hEq⟩
      refine ⟨hz,ha₀,?_,?_⟩
      · have h := (div_eq_iff ha₀).mp hEq
        linear_combination -h
      · intro h
        apply hSimple
        rw [hDer z ⟨hz,ha₀⟩,hEq,h,zero_div,neg_zero]
  let G (z : ℂ) := g (T z,z)
  have hG : Measurable G := hg.comp (hT.prodMk measurable_id)
  obtain ⟨hMeas,hArea⟩ := crossoverArc_holomorphic_weighted_fiber_area hS
    (fun z hz ↦ hA z hz.1) (fun _ hz ↦ hz.2) G hG
  have hSum (d : ℂ) : (∑' z : R d,g (d,z))=∑' z : {z : ℂ | z∈S ∧ T z=d},G z := by
    let e : R d ≃ {z : ℂ | z∈S ∧ T z=d} :=
      Equiv.subtypeEquivRight (fun z ↦ Set.ext_iff.mp (hR d) z)
    rw [← e.tsum_eq (fun z ↦ G z)]
    apply tsum_congr
    intro z
    have hZ : (e z : ℂ)=z := rfl
    unfold G
    rw [(e z).property.2,hZ]
  simp_rw [hSum]
  refine ⟨hMeas,hArea.trans ?_⟩
  rw [← lintegral_indicator hS,← lintegral_indicator hV]
  apply lintegral_congr
  intro z
  by_cases hz : z∈V
  · rw [indicator_of_mem hz]
    by_cases h : deriv T z=0
    · rw [indicator_of_notMem (show z∉S from fun hS ↦ hS.2 h)]
      have h0 := neg_eq_zero.mp ((hDer z hz).symm.trans h)
      rw [h0]
      simp
    · rw [indicator_of_mem (show z∈S from ⟨hz,h⟩),hDer z hz,norm_neg]
  · rw [indicator_of_notMem (show z∉S from fun hS ↦ hz hS.1),indicator_of_notMem hz]

end NHBandPoisson
