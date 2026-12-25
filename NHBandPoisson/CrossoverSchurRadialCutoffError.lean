module

public import NHBandPoisson.CrossoverCriticalFullRadialSchur
public import NHBandPoisson.CrossoverSchurExteriorIntegral

/-! The exact complex integral over the full radial law differs from
its tube restriction by the integral on the exterior sector. An
exterior Schur second moment controls this difference with any square
integrable complex multiplier. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l W : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "S" => (J→M)
local notation "Y" => (J→ComplexUnitary F)
local notation "Ω" => (X×S×Y)

theorem crossoverWishartRadiusBadSet_eq_compl_tube (d : ℝ) :
    (crossoverWishartRadiusBadSet (k:=k+1) d : Set S)=(ginibreScalarWishartTube d)ᶜ := by
  ext s
  simp only [crossoverWishartRadiusBadSet,ginibreScalarWishartTube,mem_compl_iff,mem_setOf_eq,not_forall,not_le]

theorem crossoverCriticalSchurRadialSectorReference_add_compl (q t ε b : ℝ)
    (ht : 0<t) (v : Y→ℝ) {A : Set S} (hA : MeasurableSet A) :
    crossoverCriticalSchurRadialSectorReference k l W q t ε b v A+
      crossoverCriticalSchurRadialSectorReference k l W q t ε b v Aᶜ=
        crossoverCriticalSchurRadialSectorReference k l W q t ε b v univ := by
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let ν := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let ω := ginibreSpectralHeatBridge (k+1) t l
  let w := ginibreAngularAbsoluteLikelihood (ginibreAngularHeatCutoff b) v
  let _ : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht l
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let ω₀ := ω.withDensity w
  let _ : SFinite ω₀ := Measure.withDensity.instSFinite (μ:=ω)
  let _ : IsFiniteMeasure μ := ⟨((Measure.restrict_le_self _).trans
    (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W q)).trans_lt ENNReal.one_lt_top⟩
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hν := Measure.restrict_add_restrict_compl (μ:=ν) hA
  change μ.prod ((ν.restrict A).prod ω₀)+μ.prod ((ν.restrict Aᶜ).prod ω₀)=
    μ.prod ((ν.restrict univ).prod ω₀)
  rw [← Measure.prod_add,← Measure.add_prod, hν,Measure.restrict_univ]

attribute [local irreducible] ginibreCanonicalShiftedSchurIntegral ginibreCanonicalSchurEnergyTail

set_option maxHeartbeats 900000 in
theorem enorm_crossoverCriticalSchur_radialCutoff_error_le
    {q t ε b d : ℝ} (ht : 0<t) (v : Y→ℝ) (a : ℂ) (z : F→ℂ)
    (y : Ω→Y) (hm : Measurable y) (w : Ω→ℂ) (hw : Measurable w)
    {H K E : ℝ≥0∞} (hH : H≠⊤) (hK : K≠⊤)
    (hWeight : (∫⁻ x,‖w x‖ₑ^2 ∂crossoverCriticalSchurRadialSectorReference k l W q t ε b v univ)≤K)
    (hMoment : (∫⁻ x,(ginibreCanonicalSchurEnergyTail a z (W:ℝ) 0 x.1 x.2.1 (y x))^2
      ∂crossoverCriticalSchurRadialSectorReference k l W q t ε b v univ)≤H)
    (hOutside : (∫⁻ x,(ginibreCanonicalSchurEnergyTail a z (W:ℝ) 0 x.1 x.2.1 (y x))^2
      ∂crossoverCriticalSchurRadialSectorReference k l W q t ε b v (crossoverWishartRadiusBadSet d))≤E) :
    let f (x : Ω) := w x*ginibreCanonicalShiftedSchurIntegral a z (W:ℝ) x.1 x.2.1 (y x)
    let P := crossoverCriticalSchurRadialSectorReference k l W q t ε b v univ
    let P₀ := crossoverCriticalPhysicalSchurReference k l W q t ε d b v
    Integrable f P ∧ Integrable f P₀ ∧
      ‖(∫ x,f x ∂P)-(∫ x,f x ∂P₀)‖ₑ≤K^(1/2:ℝ)*E^(1/2:ℝ) := by
  intro f P P₀
  let P₁ := crossoverCriticalSchurRadialSectorReference k l W q t ε b v (crossoverWishartRadiusBadSet d)
  have hP : P₀+P₁=P := by
    rw [show P₁=crossoverCriticalSchurRadialSectorReference k l W q t ε b v
        (crossoverWishartRadiusBadSet d) from rfl,crossoverWishartRadiusBadSet_eq_compl_tube]
    exact crossoverCriticalSchurRadialSectorReference_add_compl q t ε b ht v
      (measurableSet_ginibreScalarWishartTube d)
  let g (x : Ω) := ginibreCanonicalSchurEnergyTail a z (W:ℝ) 0 x.1 x.2.1 (y x)
  let ψ (x : Ω) : X×S×Y := (x.1,x.2.1,y x)
  have hψ : Measurable ψ := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hm)
  have hg : Measurable g :=
    (measurable_ginibreCanonicalSchurEnergyTail (k:=k) (l:=l) a z (W:ℝ) 0).comp hψ
  have hDom (x : Ω) : ‖f x‖ₑ≤‖w x‖ₑ*g x := by
    unfold f
    rw [enorm_mul]
    exact mul_le_mul' le_rfl (enorm_ginibreCanonicalShiftedSchurIntegral_le_tail_zero a z
      (Nat.cast_nonneg W) x.1 x.2.1 (y x))
  have hf : Measurable f := hw.mul
    ((measurable_ginibreCanonicalShiftedSchurIntegral (k:=k) (l:=l) a z (W:ℝ)).comp hψ)
  have hWeight₀ : (∫⁻ x,‖w x‖ₑ^2 ∂P)≤K := hWeight
  have hMoment₀ : (∫⁻ x,(g x)^2 ∂P)≤H := hMoment
  have hW' : (∫⁻ x,‖w x‖ₑ^2 ∂(P₀+P₁))≤K := by rw [hP]; exact hWeight₀
  have hG' : (∫⁻ x,(g x)^2 ∂(P₀+P₁))≤H := by rw [hP]; exact hMoment₀
  have hd := enorm_integral_sub_of_measure_add_and_square_envelope P₀ P₁ f w g hf hw hg hDom
    hH hK hW' hG' hOutside
  rwa [hP] at hd

end NHBandPoisson
