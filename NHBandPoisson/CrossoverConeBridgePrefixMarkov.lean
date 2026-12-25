module

public import NHBandPoisson.CrossoverConeFreePathPrefixMarkov
public import NHBandPoisson.CrossoverConeBridgePrefixLaw
public import NHBandPoisson.CrossoverConeHeatBridgeKernel

/-! The normalized heat bridge transition applies conditionally on
the whole past of the actual pinned cone path. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])

set_option maxHeartbeats 4100000 in
theorem lintegral_crossoverPinnedWeylConeBridgeLaw_prefix_later_heatBridgeKernel
    {T : ℝ} (hT : 0<T) (k : ℕ) (u w : unitInterval)
    (hu₀ : 0<u) (huw : u<w) (hw₁ : w<1) (f : Q[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let I := crossoverConeDiagonalState (0:Fin (k+1) → ℝ)
    (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p,p w)
      ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])) =
      ∫⁻ p, ∫⁻ A, f (p,A.val) ∂crossoverConeHeatBridgeKernel k R U I (crossoverPositiveConeLift (p 1))
        ∂(crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) := by
  intro R U I
  have hw₀ : 0<w := hu₀.trans huw
  have hu₁ : u<1 := huw.trans hw₁
  let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw₁)
  let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
  let hV : 0 < T*((w:ℝ)-0) := mul_pos hT (sub_pos.mpr hw₀)
  have hI : I.val=1 := by
    unfold I crossoverConeDiagonalState
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hud : T*(1-(u:ℝ))=R+U := by unfold R U; ring
  have hw' : 0<(w:ℝ) := hw₀
  have hu' : 0<(u:ℝ) := hu₀
  have huw' : (u:ℝ)<(w:ℝ) := huw
  let a : unitInterval := ⟨(u:ℝ)/(w:ℝ),(div_pos hu' hw').le,((div_lt_one hw').mpr huw').le⟩
  have hprod : (w:ℝ)*(a:ℝ)=u := by
    change (w:ℝ)*((u:ℝ)/(w:ℝ))=u
    rw [mul_comm,div_mul_cancel₀ _ hw'.ne']
  let e := crossoverConeAffinePrefix (k+1) w
  let e₀ := crossoverConeAffinePrefix (k+1) u
  let ρ := (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1])
  let μ := (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])
  let μS := (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1])
  let μV := (crossoverFreeWeylConePathLaw hV k : Measure Q[k+1])
  let ν := crossoverConeInvariantVolume k
  let d := crossoverConeIdentityHeatDensity k T 1
  let L (p : Q[k+1]) := crossoverPositiveConeLift (p 1)
  let J (A : M[k+1]) := crossoverConeHeatTransitionDensity k U (crossoverPositiveConeLift A) 1
  let D (p : Q[k+1]) := crossoverConeHeatTransitionDensity k (R+U) (L p) 1
  let g (p : Q[k+1]) := f (crossoverConeAffinePrefix (k+1) a p,p 1)
  let F (x : Q[k+1] × M[k+1]) := J x.2 * f x
  let G (p : Q[k+1]) := J (p 1) * g p
  have hE := (continuous_eval_const (1:unitInterval) : Continuous (fun p : Q[k+1] ↦ p 1)).measurable
  have hA := (continuous_crossoverConeAffinePrefix (k+1) a).measurable
  have he := (continuous_crossoverConeAffinePrefix (k+1) w).measurable
  have hL : Measurable L := (measurable_crossoverPositiveConeLift (k+1)).comp hE
  have hJ : Measurable J := (measurable_crossoverConeHeatTransitionDensity_left k U 1).comp
    (measurable_crossoverPositiveConeLift (k+1))
  have hD : Measurable D := (measurable_crossoverConeHeatTransitionDensity_left k (R+U) 1).comp hL
  have hg : Measurable g := hf.comp (hA.prodMk hE)
  have hF : Measurable F := (hJ.comp measurable_snd).mul hf
  have hG : Measurable G := (hJ.comp hE).mul hg
  have hRead (p : Q[k+1]) : f (e₀ p,p w) = g (e p) := by
    unfold g e e₀
    rw [crossoverConeAffinePrefix_comp hprod,crossoverConeAffinePrefix_one]
  have hReadF (p : Q[k+1]) : F (e₀ p,p w) = G (e p) := by
    unfold F G
    rw [hRead]
    change J (p w)*g (e p) = J (crossoverConeAffinePrefix (k+1) w p 1)*g (e p)
    rw [crossoverConeAffinePrefix_one]
  have hTilt : ρ.map e = μV.withDensity (fun p ↦ J (p 1)/d) :=
    map_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k w hw₀ hw₁
  have hJoint : (∫⁻ p, f (e₀ p,p w) ∂ρ) = (∫⁻ p, F (e₀ p,p w) ∂μ)/d := by
    simp_rw [hRead,hReadF]
    rw [← lintegral_map hg he,← lintegral_map hG he,hTilt,
      map_crossoverFreeWeylConePathLaw_prefix hT k w hw₀ hw₁]
    have hW : Measurable (fun p : Q[k+1] ↦ J (p 1)/d) := (hJ.comp hE).div measurable_const
    change (∫⁻ p, g p ∂μV.withDensity (fun p ↦ J (p 1)/d)) = (∫⁻ p, G p ∂μV)/d
    rw [lintegral_withDensity_eq_lintegral_mul _ hW hg,
      ENNReal.div_eq_inv_mul,← lintegral_const_mul d⁻¹ hG]
    apply lintegral_congr
    intro p
    change (J (p 1)/d)*g p = d⁻¹*(J (p 1)*g p)
    rw [ENNReal.div_eq_inv_mul,mul_assoc]
  let B := (crossoverConeHeatBridgeKernel k R U I).comap L hL
  have hB : IsMarkovKernel (crossoverConeHeatBridgeKernel k R U I) :=
    isMarkovKernel_crossoverConeHeatBridgeKernel hR hU k I
  let b (p : Q[k+1]) := ∫⁻ A, f (p,A.val) ∂B p
  have hb : Measurable b := (hf.comp (measurable_id.prodMap measurable_subtype_coe)).lintegral_kernel_prod_right'
  have hInner (p : Q[k+1]) :
      (∫⁻ A, crossoverConeHeatTransitionDensity k R (L p) A * F (p,A) ∂ν) = D p * b p := by
    have hfP : Measurable (fun A : P[k+1] ↦ f (p,A.val)) :=
      hf.comp (measurable_const.prodMk measurable_subtype_coe)
    have hFP : Measurable (fun A ↦ F (p,A)) := hJ.mul (hf.comp (measurable_const.prodMk measurable_id))
    have hLift (A : P[k+1]) : crossoverPositiveConeLift A.val = A :=
      Subtype.ext (crossoverPositiveConeLift_val A.property)
    have htest (A : P[k+1]) : F (p,A.val) = crossoverConeHeatTransitionDensity k U A 1 * f (p,A.val) := by
      unfold F J
      rw [hLift]
    have hNum :
        (∫⁻ A, crossoverConeHeatTransitionDensity k R (L p) A * F (p,A) ∂ν) =
        ∫⁻ A, crossoverConeHeatTransitionDensity k U A 1 * f (p,A.val) ∂crossoverFreeWeylConeKernel R k (L p) := by
      calc
        _ = ∫⁻ A, F (p,A) ∂ν.withDensity (crossoverConeHeatTransitionDensity k R (L p)) :=
          (lintegral_withDensity_eq_lintegral_mul _
            (measurable_crossoverConeHeatTransitionDensity k R (L p)) hFP).symm
        _ = _ := by
          rw [← map_val_crossoverFreeWeylConeKernel_eq_heatTransitionDensity hR k (L p),
            lintegral_map hFP measurable_subtype_coe]
          exact lintegral_congr htest
    rw [hNum]
    unfold b B
    rw [Kernel.comap_apply,lintegral_crossoverConeHeatBridgeKernel k R U (L p) I _ hfP,hI]
    change _ = D p*( (D p)⁻¹ * ∫⁻ A, crossoverConeHeatTransitionDensity k U A 1 * f (p,A.val)
      ∂crossoverFreeWeylConeKernel R k (L p))
    have h0 : D p ≠ 0 := (crossoverConeIdentityHeatDensity_pos (add_pos hR hU) k _).ne'
    have ht : D p ≠ ⊤ := crossoverConeIdentityHeatDensity_ne_top (add_pos hR hU) k _
    rw [← mul_assoc,ENNReal.mul_inv_cancel h0 ht,one_mul]
  change (∫⁻ p, f (e₀ p,p w) ∂ρ) = ∫⁻ p, b p ∂ρ.map e₀
  rw [hJoint,lintegral_crossoverFreeWeylConePathLaw_prefix_later_heat hT k u w hu₀ huw hw₁ F hF]
  have hTilt₀ : ρ.map e₀ = μS.withDensity (fun p ↦ D p/d) := by
    unfold ρ e₀
    rw [map_crossoverPinnedWeylConeBridgeLaw_prefix_heat hT k u hu₀ hu₁,hud]
  have hW₀ : Measurable (fun p : Q[k+1] ↦ D p/d) := hD.div measurable_const
  rw [hTilt₀,lintegral_withDensity_eq_lintegral_mul _ hW₀ hb]
  change (∫⁻ p, ∫⁻ A, crossoverConeHeatTransitionDensity k R (L p) A * F (p,A) ∂ν ∂μS)/d =
    ∫⁻ p, (D p/d)*b p ∂μS
  simp_rw [hInner]
  have hDb : Measurable (fun p ↦ D p * b p) := hD.mul hb
  rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul d⁻¹ hDb]
  apply lintegral_congr
  intro p
  rw [ENNReal.div_eq_inv_mul,mul_assoc]

end NHBandPoisson
