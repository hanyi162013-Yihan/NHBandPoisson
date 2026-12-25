module

public import NHBandPoisson.CrossoverConeBridgeInvariantDensity
public import NHBandPoisson.CrossoverConeHeatDensitySymmetry
public import NHBandPoisson.CrossoverConeBridgePairInvariantDensity

/-! Reflection of time preserves the one-time and two-time marginals
of the actual identity-to-identity cone bridge. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "Q[" k "]" => C(unitInterval,M[k])

theorem crossoverConeBridgeInvariantTimeSliceDensity_swap {S R : ℝ} (hS : 0<S) (hR : 0<R)
    (k : ℕ) (T : ℝ) (P : P[k+1]) :
    crossoverConeBridgeInvariantTimeSliceDensity k S R T P.val =
      crossoverConeBridgeInvariantTimeSliceDensity k R S T P.val := by
  rw [crossoverConeBridgeInvariantTimeSliceDensity_val,crossoverConeBridgeInvariantTimeSliceDensity_val,
    crossoverConeHeatTransitionDensity_to_identity hS k P,
    crossoverConeHeatTransitionDensity_to_identity hR k P]
  simp only [ENNReal.div_eq_inv_mul]
  ac_rfl

theorem map_crossoverPinnedWeylConeBridgeLaw_at_time_reflect {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p (unitInterval.symm u)) =
      (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p u) := by
  let w := unitInterval.symm u
  let S := T*((u:ℝ)-0)
  let R := T*(1-(u:ℝ))
  have hw₀ : 0<w := by
    change 0 < (w:ℝ)
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr hu₁
  have hw₁ : w<1 := by
    change (w:ℝ) < 1
    rw [unitInterval.coe_symm_eq]
    exact sub_lt_self _ hu₀
  have hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  have hR : 0<R := mul_pos hT (sub_pos.mpr hu₁)
  have hS' : T*((w:ℝ)-0)=R := by simp only [w,unitInterval.coe_symm_eq,sub_zero,R]
  have hR' : T*(1-(w:ℝ))=S := by simp only [w,unitInterval.coe_symm_eq,sub_sub_cancel,sub_zero,S]
  change (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ p w) = _
  rw [map_crossoverPinnedWeylConeBridgeLaw_at_time_invariantDensity hT k w hw₀ hw₁,
    map_crossoverPinnedWeylConeBridgeLaw_at_time_invariantDensity hT k u hu₀ hu₁]
  rw [hS',hR']
  apply withDensity_congr_ae
  filter_upwards [ae_crossoverConeInvariantVolume_posDef k] with Q hQ
  exact crossoverConeBridgeInvariantTimeSliceDensity_swap hR hS k T ⟨Q,hQ⟩

private def crossoverConeBridgePairHeatDensity (k : ℕ) (S R U T : ℝ)
    (p : P[k+1] × P[k+1]) : ℝ≥0∞ :=
  crossoverConeIdentityHeatDensity k S p.1.val * crossoverConeHeatTransitionDensity k R p.1 p.2.val *
    (crossoverConeHeatTransitionDensity k U p.2 1 / crossoverConeIdentityHeatDensity k T 1)

private theorem measurable_crossoverConeBridgePairHeatDensity (k : ℕ) (S R U T : ℝ) :
    Measurable (crossoverConeBridgePairHeatDensity k S R U T) :=
  (((measurable_crossoverConeIdentityHeatDensity k S).comp (measurable_subtype_coe.comp measurable_fst)).mul
    (measurable_crossoverConePositiveHeatTransitionDensity k R)).mul
    (((measurable_crossoverConeHeatTransitionDensity_left k U 1).comp measurable_snd).div measurable_const)

private theorem crossoverConeBridgePairHeatDensity_swap {S R U : ℝ}
    (hS : 0<S) (hR : 0<R) (hU : 0<U) (k : ℕ) (T : ℝ) (p : P[k+1] × P[k+1]) :
    crossoverConeBridgePairHeatDensity k U R S T (Prod.swap p) =
      crossoverConeBridgePairHeatDensity k S R U T p := by
  unfold crossoverConeBridgePairHeatDensity
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [crossoverConeHeatTransitionDensity_to_identity hS k p.1,
    crossoverConeHeatTransitionDensity_to_identity hU k p.2,
    crossoverConeHeatTransitionDensity_symm hR k p.2 p.1]
  simp only [ENNReal.div_eq_inv_mul]
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_reflect {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map
      (fun p ↦ (p (unitInterval.symm u),p (unitInterval.symm w))) =
      (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (fun p ↦ (p u,p w)) := by
  let a := unitInterval.symm w
  let b := unitInterval.symm u
  let S := T*((u:ℝ)-0)
  let R := T*((w:ℝ)-(u:ℝ))
  let U := T*(1-(w:ℝ))
  let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
  let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
  let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
  have ha : 0<a := by
    change 0<1-(w:ℝ)
    exact sub_pos.mpr hw
  have hab : a<b := by
    change 1-(w:ℝ)<1-(u:ℝ)
    exact sub_lt_sub_left (show (u:ℝ)<(w:ℝ) from huw) 1
  have hb : b<1 := by
    change 1-(u:ℝ)<1
    exact sub_lt_self _ hu₀
  have hS' : T*((a:ℝ)-0)=U := by simp only [a,unitInterval.coe_symm_eq,sub_zero,U]
  have hR' : T*((b:ℝ)-(a:ℝ))=R := by
    simp only [a,b,unitInterval.coe_symm_eq,R]
    ring
  have hU' : T*(1-(b:ℝ))=S := by simp only [b,unitInterval.coe_symm_eq,sub_sub_cancel,sub_zero,S]
  let E (p : Q[k+1]) := (p a,p b)
  let e : P[k+1] × P[k+1] → M[k+1] × M[k+1] := Prod.map Subtype.val Subtype.val
  let ν := (crossoverConeInvariantPositiveVolume k).prod (crossoverConeInvariantPositiveVolume k)
  let f := crossoverConeBridgePairHeatDensity k S R U T
  let g := crossoverConeBridgePairHeatDensity k U R S T
  have hE : Measurable E := (continuous_eval_const a).measurable.prodMk (continuous_eval_const b).measurable
  have he : Measurable e := measurable_subtype_coe.prodMap measurable_subtype_coe
  have hf : Measurable f := measurable_crossoverConeBridgePairHeatDensity k S R U T
  have hSwap : g = f ∘ Prod.swap := by
    funext p
    exact crossoverConeBridgePairHeatDensity_swap hS hR hU k T (Prod.swap p)
  have hComm : Prod.swap ∘ e = e ∘ Prod.swap := rfl
  change (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map (Prod.swap ∘ E) = _
  rw [← Measure.map_map measurable_swap hE]
  have hA := map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_invariantPositiveDensity hT k a b ha hab hb
  dsimp only at hA
  rw [hS',hR',hU'] at hA
  change (crossoverPinnedWeylConeBridgeLaw hT k : Measure Q[k+1]).map E = (ν.withDensity g).map e at hA
  rw [hA,map_crossoverPinnedWeylConeBridgeLaw_pair_at_times_invariantPositiveDensity hT k u w hu₀ huw hw]
  change ((ν.withDensity g).map e).map Prod.swap = (ν.withDensity f).map e
  rw [Measure.map_map measurable_swap he,hComm,← Measure.map_map he measurable_swap]
  rw [hSwap]
  change ((ν.withDensity (fun p ↦ f (Prod.swap p))).map Prod.swap).map e = _
  rw [map_withDensity_comp_measurable ν measurable_swap hf]
  rw [show ν.map Prod.swap = ν from Measure.prod_swap]

theorem crossoverConeInvariantPositiveVolume_detailed_balance {T : ℝ} (hT : 0<T) (k : ℕ) :
    let V := crossoverConeInvariantPositiveVolume k
    (V ⊗ₘ crossoverFreeWeylConeKernel T k).map Prod.swap = V ⊗ₘ crossoverFreeWeylConeKernel T k := by
  intro V
  let K := Kernel.const P[k+1] V
  let f (P Q : P[k+1]) := crossoverConeHeatTransitionDensity k T P Q.val
  let F := uncurry f
  have hf : Measurable F := measurable_crossoverConePositiveHeatTransitionDensity k T
  have hK : crossoverFreeWeylConeKernel T k = K.withDensity f := by
    ext P : 1
    rw [crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hT k P,Kernel.withDensity_apply _ hf]
    rfl
  have hMarkov : IsMarkovKernel (K.withDensity f) := by rw [←hK]; infer_instance
  have hProd : V ⊗ₘ crossoverFreeWeylConeKernel T k = (V.prod V).withDensity F := by
    rw [hK,Measure.compProd_withDensity hf]
    unfold K
    rw [Measure.compProd_const]
    rfl
  have hSymm : F = F ∘ Prod.swap := by
    funext p
    exact crossoverConeHeatTransitionDensity_symm hT k p.1 p.2
  rw [hProd]
  conv_lhs => rw [hSymm]
  change ((V.prod V).withDensity (fun p ↦ F (Prod.swap p))).map Prod.swap = _
  rw [map_withDensity_comp_measurable (V.prod V) measurable_swap hf,Measure.prod_swap]

theorem bind_crossoverConeInvariantPositiveVolume_freeHeat {T : ℝ} (hT : 0<T) (k : ℕ) :
    (crossoverConeInvariantPositiveVolume k).bind (crossoverFreeWeylConeKernel T k) =
      crossoverConeInvariantPositiveVolume k := by
  let V := crossoverConeInvariantPositiveVolume k
  let K := crossoverFreeWeylConeKernel T k
  have hSnd : (V ⊗ₘ K).snd = V.bind K := by
    ext s hs
    change (V ⊗ₘ K).map Prod.snd s = V.bind K s
    rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (hs.preimage measurable_snd),
      Measure.bind_apply hs K.measurable.aemeasurable]
    rfl
  have hRev := crossoverConeInvariantPositiveVolume_detailed_balance hT k
  change (V ⊗ₘ K).map Prod.swap = V ⊗ₘ K at hRev
  have h := congrArg Measure.snd hRev
  rw [Measure.snd_map_swap,Measure.fst_compProd,hSnd] at h
  exact h.symm

end NHBandPoisson
