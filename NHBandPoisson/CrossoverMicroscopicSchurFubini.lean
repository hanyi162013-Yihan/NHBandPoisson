module

public import NHBandPoisson.CrossoverCanonicalMicroscopicCoordinates
public import NHBandPoisson.CrossoverRetainedSchurFubini

/-! The unbounded microscopic Schur coordinate can be the outer
integral, with the exact constant normalization after rescaling. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "Y" => (J→ComplexUnitary F)
local notation "B" => FlagLowerEntry (k+1)
local notation "T" => B→ℂ

theorem integrable_schur_prod_comp_inv_smul (P : Measure Ω) [SFinite P]
    (f : Ω×T→ℂ) (hf : Measurable f) (hI : Integrable f (P.prod volume))
    {s : ℝ} (hs : 0<s) :
    Integrable (fun p : Ω×T ↦ f (p.1,s⁻¹ • p.2)) (P.prod volume) := by
  have hsnd : Measurable (fun p : Ω×T ↦ s⁻¹ • p.2) :=
    measurable_snd.const_smul (s⁻¹:ℝ)
  have hF : Measurable (fun p : Ω×T ↦ f (p.1,s⁻¹ • p.2)) :=
    hf.comp (measurable_fst.prodMk hsnd)
  obtain ⟨h₁,h₂⟩ := (integrable_prod_iff hf.aestronglyMeasurable).mp hI
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [h₁] with x hx
    exact hx.comp_smul (inv_ne_zero hs.ne')
  · have hEq (x : Ω) :
        (∫ t : T,‖f (x,s⁻¹ • t)‖) =
          s^Module.finrank ℝ T*(∫ t : T,‖f (x,t)‖) := by
      simpa only [smul_eq_mul] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume:Measure T) (fun t : T ↦ ‖f (x,t)‖) hs.le)
    exact (h₂.const_mul _).congr (Eventually.of_forall fun x ↦ (hEq x).symm)

theorem integrable_and_integral_schur_prod_rescaled
    (P : Measure Ω) [SFinite P] (q : Ω×T→ℂ) (hq : Measurable q)
    (hI : Integrable q (P.prod volume)) {s : ℝ} (hs : 0<s)
    (L : Ω→ℂ) (c : ℂ) (hL : ∀ v,L v=c*(∫ u,q (v,s⁻¹ • u))) :
    let f (p : Ω×T) := q (p.1,s⁻¹ • p.2)
    Integrable f (P.prod volume) ∧
    Integrable (fun u ↦ ∫ v,f (v,u) ∂P) ∧
    (∫ v,L v ∂P)=c*(∫ u,∫ v,f (v,u) ∂P) := by
  intro f
  have hf := integrable_schur_prod_comp_inv_smul P q hq hI hs
  refine ⟨hf,hf.integral_prod_right,?_⟩
  calc
    _ = ∫ v,c*(∫ u,f (v,u)) ∂P := integral_congr_ae (Eventually.of_forall hL)
    _ = _ := by rw [integral_const_mul,← integral_prod f hf,integral_prod_symm f hf]

end NHBandPoisson
