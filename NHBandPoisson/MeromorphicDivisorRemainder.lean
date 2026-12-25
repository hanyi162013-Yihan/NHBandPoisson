module

public import NHBandPoisson.DivisorDiskKernels
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Meromorphic.LogDeriv
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Meromorphic.RCLike
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Separate the zeros and poles in a disk from a holomorphic factor
without zeros, and normalize the radial logarithms at the disk diameter. -/

@[expose] public section

open Filter Metric Set MeromorphicOn Function.FactorizedRational
open scoped Topology BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem exists_holomorphic_divisor_remainder {f : ℂ → ℂ} (hM : Meromorphic f)
    (hN : ∃ z, meromorphicOrderAt f z≠⊤) (c : ℂ) {R : ℝ} (hR : 0<R) :
    ∃ g : ℂ → ℂ,
      let U := closedBall c R
      let D := divisor f U
      let s := (D.finiteSupport (isCompact_closedBall c R)).toFinset
      AnalyticOnNhd ℂ g U ∧ (∀ w∈U, g w≠0) ∧
      ((fun w ↦ Real.log ‖f w‖) =ᶠ[codiscreteWithin U]
        fun w ↦ Real.log ‖g w‖+∑ u ∈ s, (D u:ℝ)*Real.log (‖w-u‖/(2*R))) ∧
      (logDeriv f =ᶠ[codiscreteWithin U]
        fun w ↦ logDeriv g w+∑ u ∈ s, (D u:ℂ)*(w-u)⁻¹) := by
  classical
  let U := closedBall c R
  let D := divisor f U
  have hD : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  let s := hD.toFinset
  let φ : ℂ → ℂ := ∏ᶠ u, (· - u)^D u
  have hF : MeromorphicOn f U := fun w _ ↦ hM w
  have hOrd (w : ℂ) : meromorphicOrderAt f w≠⊤ :=
    hM.exists_meromorphicOrderAt_ne_top_iff_forall.mp hN w
  obtain ⟨v,hv,hv₀,hVeq⟩ := hF.extract_zeros_poles (fun w ↦ hOrd w) hD
  let b := (∑ u ∈ s, (D u:ℝ))*Real.log (2*R)
  let g (w : ℂ) := (Real.exp b:ℂ)*v w
  have hScale : (Real.exp b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hg : AnalyticOnNhd ℂ g U := fun w hw ↦ analyticAt_const.mul (hv w hw)
  have hg₀ (w : ℂ) (hw : w∈U) : g w≠0 := mul_ne_zero hScale (hv₀ ⟨w,hw⟩)
  refine ⟨g,hg,hg₀,?_,?_⟩
  · have hLog := MeromorphicOn.extract_zeros_poles_log hv₀ hVeq
    have hs : (↑s:Set ℂ)ᶜ ∈ codiscreteWithin U :=
      compl_finite_mem_codiscreteWithin s.finite_toSet
    filter_upwards [hLog,self_mem_codiscreteWithin U,hs] with w hw hwU hwS
    have hVw : v w≠0 := hv₀ ⟨w,hwU⟩
    have hSupp : Function.support (fun u ↦ fun z : ℂ ↦ (D u:ℝ)*Real.log ‖z-u‖) ⊆ ↑s := by
      intro u hu
      apply hD.mem_toFinset.mpr
      by_contra hz
      apply Function.mem_support.mp hu
      funext z
      simp [Function.notMem_support.mp hz]
    change Real.log ‖f w‖ = ((∑ᶠ u, fun z : ℂ ↦ (D u:ℝ)*Real.log ‖z-u‖) +
      (fun z ↦ Real.log ‖v z‖)) w at hw
    rw [finsum_eq_sum_of_support_subset _ hSupp,Pi.add_apply,Finset.sum_apply] at hw
    have hScaleLog : Real.log ‖g w‖ = Real.log ‖v w‖+b := by
      unfold g
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hVw),Real.log_exp]
      ring
    have hTerm (u : ℂ) (hu : u∈s) :
        (D u:ℝ)*Real.log (‖w-u‖/(2*R)) =
        (D u:ℝ)*Real.log ‖w-u‖-(D u:ℝ)*Real.log (2*R) := by
      have hwu : w≠u := fun he ↦ hwS (he ▸ hu)
      rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwu)) (by positivity)]
      ring
    change Real.log ‖f w‖ = Real.log ‖g w‖+_
    rw [hw,hScaleLog,Finset.sum_congr rfl hTerm,Finset.sum_sub_distrib,← Finset.sum_mul]
    unfold b
    ring
  · have hφ : MeromorphicOn φ U := (Function.FactorizedRational.meromorphicNFOn D U).meromorphicOn
    have hφ₀ (w : ℂ) (_ : w∈U) : meromorphicOrderAt φ w≠⊤ :=
      Function.FactorizedRational.meromorphicOrderAt_ne_top D
    have hV₀ (w : ℂ) (hw : w∈U) : meromorphicOrderAt v w≠⊤ := by
      rw [(hv w hw).meromorphicOrderAt_eq,(hv w hw).analyticOrderAt_eq_zero.mpr (hv₀ ⟨w,hw⟩)]
      simp
    have hEq : f =ᶠ[codiscreteWithin U] (φ*v) := by
      filter_upwards [hVeq] with w hw
      exact hw
    have hEqD := hF.deriv_eventuallyEq_codiscreteWithin (hφ.mul hv.meromorphicOn) hEq
    have hLogDer : logDeriv f =ᶠ[codiscreteWithin U] logDeriv (φ*v) := by
      filter_upwards [hEqD,hEq] with w hwD hw
      change deriv f w/f w=deriv (φ*v) w/(φ*v) w
      rw [hwD,hw]
    have hMul := hφ.logDeriv_mul_eventuallyEq hv.meromorphicOn hφ₀ hV₀
    have hFactor (u : ℂ) : MeromorphicOn (fun w : ℂ ↦ w-u) U := by fun_prop
    have hFactor₀ (u w : ℂ) (_ : w∈U) : meromorphicOrderAt (fun z : ℂ ↦ z-u) w≠⊤ := by
      by_cases he : w=u
      · subst w
        simp [meromorphicOrderAt_id_sub_const]
      · have hA : AnalyticAt ℂ (fun z : ℂ ↦ z-u) w := analyticAt_id.sub analyticAt_const
        rw [hA.meromorphicOrderAt_eq,hA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr he)]
        simp
    have hProd := MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq hD hFactor hFactor₀
    filter_upwards [hLogDer.trans hMul,hProd] with w hw hProdw
    change logDeriv φ w = ∑ᶠ u, D u • logDeriv (fun z : ℂ ↦ z-u) w at hProdw
    have hInv (u : ℂ) : logDeriv (fun z : ℂ ↦ z-u) w=(w-u)⁻¹ := by
      change deriv (fun z : ℂ ↦ z-u) w/(w-u)=(w-u)⁻¹
      have hDer : HasDerivAt (fun z : ℂ ↦ z-u) 1 w := (hasDerivAt_id w).sub_const u
      rw [hDer.deriv,one_div]
    simp_rw [hInv,zsmul_eq_mul] at hProdw
    have hSupp : Function.support (fun u ↦ (D u:ℂ)*(w-u)⁻¹)⊆↑s := by
      intro u hu
      apply hD.mem_toFinset.mpr
      by_contra hz
      exact (Function.mem_support.mp hu) (by simp [Function.notMem_support.mp hz])
    rw [finsum_eq_sum_of_support_subset _ hSupp] at hProdw
    change logDeriv f w = logDeriv φ w+logDeriv v w at hw
    change logDeriv f w = logDeriv g w+_
    rw [hw,hProdw,logDeriv_const_mul w _ hScale]
    exact add_comm _ _

end NHBandPoisson
