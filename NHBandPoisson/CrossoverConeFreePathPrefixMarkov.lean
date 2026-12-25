module

public import NHBandPoisson.CrossoverConeFreePathPrefixHeat

/-! The free cone path retains its law under a prefix rescaling and
has a heat transition to any later time, given the complete past. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Q[" k "]" => C(unitInterval,M[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)

set_option maxHeartbeats 1600000 in
theorem map_crossoverFreeWeylConePathLaw_prefix {T : ℝ} (hT : 0<T)
    (k : ℕ) (u : unitInterval) (hu₀ : 0<u) (hu₁ : u<1) :
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map (crossoverConeAffinePrefix (k+1) u) =
      (crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]) := by
  intro hS
  let hR : 0 < T*(1-(u:ℝ)) := mul_pos hT (sub_pos.mpr hu₁)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  let μ := (crossoverFreeCholeskyState hS v k : Measure X[k+1])
  let ν := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let E (p : Q[k+1]) := (crossoverConeAffinePrefix (k+1) u p,p 1)
  let F := crossoverCholeskyConeReadout (k+1)
  let A (x : X[k+1]) : M[k+1] := x.2 1
  let J (p : X[k+1] × M[k+1]) := (F p.1,(A p.1*p.2)*(A p.1*p.2)ᴴ)
  have hA : Continuous A := (continuous_eval_const (1:unitInterval)).comp continuous_snd
  have hF := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hJ : Measurable J := by
    let m (p : X[k+1] × M[k+1]) : M[k+1] := A p.1*p.2
    have hm : Continuous m := (hA.comp continuous_fst).matrix_mul continuous_snd
    exact (hF.comp measurable_fst).prodMk (hm.matrix_mul hm.matrix_conjTranspose).measurable
  have hE : Measurable E := (continuous_crossoverConeAffinePrefix (k+1) u).measurable.prodMk
    (continuous_eval_const (1:unitInterval)).measurable
  have h := map_crossoverFreeWeylConePathLaw_prefix_terminal_split hT k u hu₀ hu₁
  change (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map E = (μ.prod ν).map J at h
  have h' := congrArg (fun ρ : Measure (Q[k+1] × M[k+1]) ↦ ρ.map Prod.fst) h
  change ((crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map E).map Prod.fst =
    ((μ.prod ν).map J).map Prod.fst at h'
  rw [Measure.map_map measurable_fst hE,Measure.map_map measurable_fst hJ] at h'
  change _ = (μ.prod ν).map (F ∘ Prod.fst) at h'
  rw [← Measure.map_map hF measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul] at h'
  exact h'

theorem crossoverConeAffinePrefix_comp {k : ℕ} {a b u : unitInterval}
    (h : (b:ℝ)*(a:ℝ)=u) (p : Q[k]) :
    crossoverConeAffinePrefix k a (crossoverConeAffinePrefix k b p) =
      crossoverConeAffinePrefix k u p := by
  apply ContinuousMap.ext
  intro t
  change p (crossoverAffineTime 0 b _ (crossoverAffineTime 0 a _ t)) =
    p (crossoverAffineTime 0 u _ t)
  apply congrArg p
  apply Subtype.ext
  change ((b:ℝ)-0)*(((a:ℝ)-0)*(t:ℝ)+0)+0 = ((u:ℝ)-0)*(t:ℝ)+0
  simp only [sub_zero,add_zero,← mul_assoc,h]

set_option maxHeartbeats 2500000 in
theorem lintegral_crossoverFreeWeylConePathLaw_prefix_later_heat {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw₁ : w<1)
    (f : Q[k+1] × M[k+1] → ℝ≥0∞) (hf : Measurable f) :
    let R := T*((w:ℝ)-(u:ℝ))
    let hS : 0 < T*((u:ℝ)-0) := mul_pos hT (sub_pos.mpr hu₀)
    (∫⁻ p, f (crossoverConeAffinePrefix (k+1) u p,p w)
      ∂(crossoverFreeWeylConePathLaw hT k : Measure Q[k+1])) =
      ∫⁻ p, ∫⁻ A, crossoverConeHeatTransitionDensity k R (crossoverPositiveConeLift (p 1)) A * f (p,A)
        ∂crossoverConeInvariantVolume k ∂(crossoverFreeWeylConePathLaw hS k : Measure Q[k+1]) := by
  intro R hS
  have hw₀ : 0<w := hu₀.trans huw
  have hw' : 0<(w:ℝ) := hw₀
  have hu' : 0<(u:ℝ) := hu₀
  have huw' : (u:ℝ)<(w:ℝ) := huw
  let a : unitInterval := ⟨(u:ℝ)/(w:ℝ), (div_pos hu' hw').le, ((div_lt_one hw').mpr huw').le⟩
  have ha₀ : 0<a := div_pos hu' hw'
  have ha₁ : a<1 := (div_lt_one hw').mpr huw'
  have hprod : (w:ℝ)*(a:ℝ)=u := by
    change (w:ℝ)*((u:ℝ)/(w:ℝ))=u
    rw [mul_comm,div_mul_cancel₀ _ hw'.ne']
  let V := T*((w:ℝ)-0)
  let hV : 0<V := mul_pos hT (sub_pos.mpr hw₀)
  let hSa : 0 < V*((a:ℝ)-0) := mul_pos hV (sub_pos.mpr ha₀)
  have hS' : V*((a:ℝ)-0) = T*((u:ℝ)-0) := by
    unfold V
    rw [sub_zero,sub_zero,sub_zero,mul_assoc,hprod]
  have hR' : V*(1-(a:ℝ))=R := by
    unfold V R
    rw [sub_zero,mul_assoc,mul_sub,mul_one,hprod]
  let e := crossoverConeAffinePrefix (k+1) w
  let g (p : Q[k+1]) := f (crossoverConeAffinePrefix (k+1) a p,p 1)
  have he : Measurable e := (continuous_crossoverConeAffinePrefix (k+1) w).measurable
  have hg : Measurable g := hf.comp
    ((continuous_crossoverConeAffinePrefix (k+1) a).measurable.prodMk
      (continuous_eval_const (1:unitInterval)).measurable)
  have hRead (p : Q[k+1]) : f (crossoverConeAffinePrefix (k+1) u p,p w) = g (e p) := by
    unfold g e
    rw [crossoverConeAffinePrefix_comp hprod,crossoverConeAffinePrefix_one]
  simp_rw [hRead]
  rw [← lintegral_map hg he,map_crossoverFreeWeylConePathLaw_prefix hT k w hw₀ hw₁]
  change (∫⁻ p, g p ∂(crossoverFreeWeylConePathLaw hV k : Measure Q[k+1])) = _
  have h := lintegral_crossoverFreeWeylConePathLaw_prefix_terminal_heat hV k a ha₀ ha₁ f hf
  let μ (t : {r : ℝ // 0<r}) := (crossoverFreeWeylConePathLaw t.property k : Measure Q[k+1])
  have hμ : μ ⟨_,hSa⟩ = μ ⟨_,hS⟩ :=
    congrArg μ (Subtype.ext hS')
  change (∫⁻ p, g p ∂(crossoverFreeWeylConePathLaw hV k : Measure Q[k+1])) =
    ∫⁻ p, ∫⁻ A, crossoverConeHeatTransitionDensity k (V*(1-(a:ℝ)))
      (crossoverPositiveConeLift (p 1)) A * f (p,A)
      ∂crossoverConeInvariantVolume k ∂μ ⟨_,hSa⟩ at h
  rw [hR',hμ] at h
  exact h

end NHBandPoisson
