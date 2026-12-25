module

public import NHBandPoisson.HolomorphicFiberArea
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Change variables from a single affine coefficient to roots of a
holomorphic function at points where that coefficient acts. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem deriv_affine_holomorphic_parameter {a b : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) (h : a z ≠ 0) :
    deriv (fun w ↦ -b w/a w) z = -(((-b z/a z) * deriv a z + deriv b z)/a z) := by
  have ht := (hb.differentiableAt.hasDerivAt.neg.div ha.differentiableAt.hasDerivAt h).deriv
  change deriv (fun w ↦ -b w/a w) z =
    (-deriv b z * a z - (-b z) * deriv a z)/a z^2 at ht
  rw [ht]
  field_simp
  ring

/-- The simple roots of `d * a(z) + b(z)` in `U` where `a(z) ≠ 0`
obey scalar Kac–Rice with an arbitrary Borel density `g` for `d`. -/
theorem affine_holomorphic_root_area {a b : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a univ) (hb : AnalyticOnNhd ℂ b univ)
    {U : Set ℂ} (hU : MeasurableSet U) :
    let T : ℂ → ℂ := fun z ↦ -b z/a z
    let N : ℂ → ℝ≥0∞ := fun d ↦
      ↑({z : ℂ | z ∈ U ∧ a z ≠ 0 ∧ d * a z + b z = 0 ∧
        d * deriv a z + deriv b z ≠ 0} : Set ℂ).encard
    Measurable N ∧ ∀ g : ℂ → ℝ≥0∞, Measurable g →
      (∫⁻ d, N d * g d) =
        ∫⁻ z in U ∩ {z | a z ≠ 0},
          ENNReal.ofReal (‖(T z * deriv a z + deriv b z)/a z‖ ^ 2) * g (T z) := by
  intro T N
  let V := U ∩ {z | a z ≠ 0}
  let S := V ∩ {z | deriv T z ≠ 0}
  have hV : MeasurableSet V := hU.inter
    (measurableSet_eq_fun (continuousOn_univ.mp ha.continuousOn).measurable measurable_const).compl
  have hS : MeasurableSet S :=
    hV.inter (measurableSet_eq_fun (measurable_deriv T) measurable_const).compl
  have hA (z : ℂ) (hz : z ∈ V) : AnalyticAt ℂ T z :=
    (hb z (mem_univ _)).neg.div (ha z (mem_univ _)) hz.2
  have hD (z : ℂ) (hz : z ∈ V) :
      deriv T z = -((T z * deriv a z + deriv b z)/a z) :=
    deriv_affine_holomorphic_parameter (ha z (mem_univ _)) (hb z (mem_univ _)) hz.2
  obtain ⟨hM,hArea⟩ := holomorphic_fiber_area hS (fun z hz ↦ hA z hz.1) (fun _ hz ↦ hz.2)
  have hCount (d : ℂ) : N d = (↑({z | z ∈ S ∧ T z = d} : Set ℂ).encard : ℝ≥0∞) := by
    apply congrArg (fun t : Set ℂ ↦ (↑t.encard : ℝ≥0∞))
    ext z
    constructor
    · rintro ⟨hz,ha0,hz₁,hz₂⟩
      have hd : T z = d := by
        apply (div_eq_iff ha0).mpr
        linear_combination -hz₁
      refine ⟨⟨⟨hz,ha0⟩,?_⟩,hd⟩
      change deriv T z ≠ 0
      rw [hD z ⟨hz,ha0⟩,hd]
      exact neg_ne_zero.mpr (div_ne_zero hz₂ ha0)
    · rintro ⟨⟨⟨hz,ha0⟩,hDer⟩,hd⟩
      refine ⟨hz,ha0,?_,?_⟩
      · have hd' := (div_eq_iff ha0).mp hd
        linear_combination -hd'
      · change deriv T z ≠ 0 at hDer
        rw [hD z ⟨hz,ha0⟩,hd] at hDer
        exact fun h ↦ hDer (by rw [h,zero_div,neg_zero])
  have hEq : N = fun d ↦ (↑({z | z ∈ S ∧ T z = d} : Set ℂ).encard : ℝ≥0∞) :=
    funext hCount
  rw [hEq]
  refine ⟨hM,?_⟩
  intro g hg
  rw [hArea g hg, ← lintegral_indicator hS, ← lintegral_indicator hV]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ V
  · rw [indicator_of_mem hz]
    by_cases hd : deriv T z = 0
    · have hnot : z ∉ S := fun h ↦ h.2 hd
      have hz₀ : (T z * deriv a z + deriv b z)/a z = 0 :=
        neg_eq_zero.mp ((hD z hz).symm.trans hd)
      rw [indicator_of_notMem hnot, hz₀]
      simp
    · rw [indicator_of_mem (show z ∈ S from ⟨hz,hd⟩), hD z hz, norm_neg]
  · rw [indicator_of_notMem (fun h : z ∈ S ↦ hz h.1), indicator_of_notMem hz]

end NHBandPoisson
