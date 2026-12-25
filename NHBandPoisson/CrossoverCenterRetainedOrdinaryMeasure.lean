module

public import NHBandPoisson.CrossoverCenterAngularHaarRestriction
public import NHBandPoisson.CrossoverCenterOrdinaryRadialTransport
public import NHBandPoisson.CrossoverCenterHaarAnchorTransport
public import NHBandPoisson.CrossoverSpatialRadialPolarTransport
public import NHBandPoisson.GinibreRadialTiltNormalization
public import NHBandPoisson.PoissonNearestGapCoordinateLaw

/-! The radial and angular changes of measure, including the independent
Haar anchor, combine in the original spatial radial-polar measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Ω[k,l]

theorem map_ginibreClosedHeightReadout_closedHaar_withDensity (k l : ℕ)
    (g : (Fin (l+1)→ComplexUnitary (Fin k))→ℝ≥0∞) (hg : Measurable g) :
    let A := complexUnitaryHaar (Fin k)
    let ν := ginibreClosedHaarIncrementMeasure k l
    let f (p : ComplexUnitary (Fin k) × (Fin (l+1)→ComplexUnitary (Fin k))) :=
      ginibreClosedHeightReadout p.1 p.2
    (A.prod (ν.withDensity g)).map f =
      (Measure.pi (fun _ : Fin (l+1) ↦ A)).withDensity (g ∘ ginibreCyclicHeightIncrements) := by
  intro A ν f
  have h := measurePreserving_ginibreClosedHeightReadout_closedHaar k l
  let : IsProbabilityMeasure ν := by
    unfold ν ginibreClosedHaarIncrementMeasure
    exact (Measure.isProbabilityMeasure_map_iff (measurable_ginibreClosedIncrements l).aemeasurable).mpr inferInstance
  have hClosed : ∀ᵐ u ∂ν, ginibreOrderedFinProduct u=1 := by
    unfold ν ginibreClosedHaarIncrementMeasure
    have hSet : MeasurableSet {u : J[l]→ComplexUnitary (Fin k) | ginibreOrderedFinProduct u=1} :=
      (continuous_ginibreOrderedFinProduct _).measurable (measurableSet_singleton (1:ComplexUnitary (Fin k)))
    exact (ae_map_iff (measurable_ginibreClosedIncrements l).aemeasurable hSet).mpr
      (ae_of_all _ ginibreOrderedFinProduct_closedIncrements)
  have hAE :
      (fun p : ComplexUnitary (Fin k) × (Fin (l+1)→ComplexUnitary (Fin k)) ↦ g p.2) =ᵐ[A.prod ν]
        fun p ↦ (g ∘ ginibreCyclicHeightIncrements) (f p) := by
    filter_upwards [(measurePreserving_snd (μ:=A) (ν:=ν)).quasiMeasurePreserving.ae hClosed] with p hp
    exact congrArg g (ginibreCyclicHeightIncrements_readout p.1 p.2 hp).symm
  rw [prod_withDensity_right hg,withDensity_congr_ae hAE,
    map_withDensity_comp_measurable _ h.measurable (hg.comp measurable_ginibreCyclicHeightIncrements),h.map_eq]

theorem crossoverSpatialRadialPolarNormalization_mul_centerOrdinaryTilt (k l W : ℕ)
    (hW : 0<W) :
    crossoverSpatialRadialPolarNormalization k l W *
      (ginibreWishartTiltMass (W:ℝ) (k+1) (W-(k+1)))^(l+1) =
      (crossoverCompactAngularTangentVolume k l (W-(k+1)))⁻¹ := by
  let p := W-(k+1)
  let a := ginibreScaledWishartDensityConstant (W:ℝ) (k+1) p
  let b := ginibreScaledWishartDensityConstant (W:ℝ) (k+1) 0
  let c := ginibreWishartTiltMass (W:ℝ) (k+1) p
  let d := crossoverCompactAngularTangentVolume k l p
  have hb₀ : b≠0 := ginibreScaledWishartDensityConstant_ne_zero _ (Nat.cast_pos.mpr hW) _ _
  have hbF : b≠⊤ := ginibreScaledWishartDensityConstant_ne_top _ _ _
  have h := ginibreScaledWishartDensityConstant_mul_tiltMass (W:ℝ) (Nat.cast_pos.mpr hW) (k+1) p
  change a*c=b at h
  calc
    _ = (a^(l+1)*c^(l+1))*(b^(l+1))⁻¹*d⁻¹ := by
      change (a^(l+1)*d⁻¹*(b^(l+1))⁻¹)*c^(l+1)=_
      ac_rfl
    _ = _ := by
      rw [← mul_pow,h,ENNReal.mul_inv_cancel (pow_ne_zero _ hb₀) (ENNReal.pow_ne_top hbF),one_mul]

def crossoverCenterRetainedOrdinaryCoefficient (k l W : ℕ) : ℝ≥0∞ :=
  let t := 3/(2*(W:ℝ))
  let D := crossoverCompactCyclicLinearJacobian (k+1) l 0 *
    (ginibreHeatGaussianPrefactor (k+1) t)^(l+1)
  ginibreSpectralHeatKernel (k+1) ((l+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹ *
    (crossoverCompactAngularTangentVolume k l (W-(k+1)))⁻¹

def crossoverCenterRetainedOrdinaryDensity (k l W : ℕ) (R b : ℝ)
    (p : S[k,l] × Ω[k,l]) : ℝ≥0∞ :=
  crossoverCenterWishartFieldDetPower (W-(k+1)) p.1 *
    (crossoverCenterPhysicalAngularChart k l R b).indicator
      (fun y ↦ ENNReal.ofReal (∏ i, ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^(W-(k+1))))
      (ginibreCyclicHeightIncrements p.2)

set_option maxHeartbeats 12000000 in
theorem CrossoverCenterAngularChart.exists_retainedOrdinaryMeasure
    {k : ℕ} {l W : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {RMax : ℝ} (hMax : 0<RMax) :
    ∃ R b₀ : ℝ, 0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤δ ∧
    ∀ b, 0<b → b≤b₀ →
    ∀ᶠ n in atTop,
      let t := 3/(2*(W n:ℝ))
      let E := @ginibreProductExponential (k+1) J[l n] _
      let A := complexUnitaryHaar F[k]
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      let ρ := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let read (p : C[k,l n]) := (crossoverSpatialRadialRead k (l n) p.1,p.2)
      let f (p : S[k,l n] × (G[k]×Ω[k,l n])) :=
        (p.1,ginibreClosedHeightReadout p.2.1 (E (Z n p.2.2)))
      let d := crossoverCenterRetainedOrdinaryDensity k (l n) (W n) R b
      MeasurableSet (crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      (∀ᵐ u ∂ν,E (Z n u)∈crossoverCenterPhysicalAngularChart k (l n) R b) ∧ Measurable d ∧
      (((crossoverSpatialFullRadialAngularMeasure k (l n) (W n)).map read).withDensity d) =
        crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n) •
          (ρ.prod (A.prod ν)).map f := by
  obtain ⟨R,b₀,hR,hRMax,hb₀,hbδ,H⟩ := h.exists_hardCutoffHaarTransport hδ hζ hZ hW hWidth hMax
  refine ⟨R,b₀,hR,hRMax,hb₀,hbδ,?_⟩
  intro b hb hbb
  filter_upwards [H b hb hbb,hWidth.eventually_ge_atTop (k+1)] with n hn hnW
  intro t E A ν ρ read f d
  let D := crossoverCompactCyclicLinearJacobian (k+1) (l n) 0 *
    (ginibreHeatGaussianPrefactor (k+1) t)^(l n+1)
  obtain ⟨hCut,hSupported,hAngular⟩ := hn
  let σ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
  let σ₀ := Measure.pi (fun _ : J[l n] ↦ A)
  let ρ₀ := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (k+1) (k+1))
  let a := ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹
  let c := (ginibreWishartTiltMass (W n:ℝ) (k+1) (W n-(k+1)))^(l n+1)
  let p := crossoverSpatialRadialPolarNormalization k (l n) (W n)
  let w := crossoverCenterWishartFieldDetPower (J:=J[l n]) (k:=k+1) (W n-(k+1))
  let g : Ω[k,l n] → ℝ≥0∞ :=
    (crossoverCenterPhysicalAngularChart k (l n) R b).indicator
      (fun y ↦ ENNReal.ofReal (∏ i, ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^(W n-(k+1))))
  let Y (z : G[k] × Ω[k,l n]) := ginibreClosedHeightReadout z.1 z.2
  let m := Prod.map (id : G[k]→G[k]) (E ∘ Z n)
  have ht : 0<t := by unfold t; positivity [hW n]
  let : IsProbabilityMeasure (ginibreSpectralHeatBridge (k+1) t (l n)) :=
    isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht (l n)
  let : SFinite ν := by unfold ν; infer_instance
  let : SFinite (A.prod ν) := by infer_instance
  have hM : Measurable m := measurable_id.prodMap (continuous_ginibreProductExponential.measurable.comp (hZ n))
  have hY : Measurable Y := measurable_ginibreClosedHeightReadout (l n)
  have hg : Measurable g := ((continuous_finsetProd _ fun i _ ↦
    ((continuous_crossoverCompactAngularSiteOfIncrements i).matrix_det.norm).pow _).measurable.ennreal_ofReal).indicator hCut
  have hw : Measurable w := measurable_crossoverCenterWishartFieldDetPower _
  have hg' : Measurable (g ∘ ginibreCyclicHeightIncrements) := hg.comp measurable_ginibreCyclicHeightIncrements
  refine ⟨hCut,hSupported,(hw.comp measurable_fst).mul (hg'.comp measurable_snd),?_⟩
  have hRad : ρ₀.withDensity w=c • ρ :=
    ginibreScaledWishartField_withDensity_centerOrdinary k (l n) (W n) (hW n) hnW
  have hHaar : σ₀.withDensity (g ∘ ginibreCyclicHeightIncrements) =
      a • (A.prod ν).map (Y ∘ m) := by
    rw [← map_ginibreClosedHeightReadout_closedHaar_withDensity (k+1) (l n) g hg]
    change (A.prod (σ.withDensity g)).map Y=_
    rw [show σ.withDensity g=a • ν.map (E ∘ Z n) from hAngular,
      Measure.prod_smul_right,Measure.map_smul _ hY.aemeasurable]
    congr 1
    rw [← Measure.map_id (μ:=A),Measure.map_prod_map A ν measurable_id
      (continuous_ginibreProductExponential.measurable.comp (hZ n)),Measure.map_id,Measure.map_map hY hM]
  have hMap : (crossoverSpatialFullRadialAngularMeasure k (l n) (W n)).map read=p • ρ₀.prod σ₀ :=
    map_crossoverSpatialFullRadialAngularMeasure_eq_WishartHaar k (l n) (W n) (hW n)
  have hm : Measurable (Y ∘ m) := hY.comp hM
  rw [hMap,withDensity_smul_measure]
  change p • ((ρ₀.prod σ₀).withDensity (fun x ↦ w x.1*(g ∘ ginibreCyclicHeightIncrements) x.2)) = _
  rw [← prod_withDensity hw hg',hRad,hHaar,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,smul_smul]
  have hCoeff : (p*c)*a = a*(crossoverCompactAngularTangentVolume k (l n) (W n-(k+1)))⁻¹ := by
    rw [show p*c=_ from crossoverSpatialRadialPolarNormalization_mul_centerOrdinaryTilt k (l n) (W n) (hW n),mul_comm]
  have hProd : ρ.prod ((A.prod ν).map (Y ∘ m)) = (ρ.prod (A.prod ν)).map f := by
    rw [← Measure.map_id (μ:=ρ),Measure.map_prod_map ρ (A.prod ν) measurable_id hm,Measure.map_id]
    rfl
  rw [hCoeff,hProd]
  rfl

end NHBandPoisson
