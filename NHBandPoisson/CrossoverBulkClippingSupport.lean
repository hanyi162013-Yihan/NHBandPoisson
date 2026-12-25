module

public import NHBandPoisson.CrossoverBulkRetainedClipIntegral
public import NHBandPoisson.CrossoverBulkRadialRatioAllAnchors
public import NHBandPoisson.CrossoverBulkRetainedHeatCutoff

/-! On the shrinking normalized chart the fixed hard angular and
radial restrictions are eventually automatic. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "Y[" l "]" => J[l]→G
local notation "R[" l "]" => J[l]→M
local notation "V[" l "]" => J[l]×(F×F)→ℝ
local notation "C[" l "]" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "E[" l "]" => R[l]×(Y[l]×C[l])

set_option maxHeartbeats 4800000 in
theorem eventually_crossoverBulkRawSchurMark_clipping_support_movingOffsets
    {δ τ εU ρ eH eS : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (hρ : 0<ρ) (heH : 0<eH) (heHU : eH≤εU) (heHS : eH≤eS)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hL : ∀ n,3≤l n+1) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (hBulk : ∀ n,δ≤1-‖a n‖^2) (d : ℕ→F→ℂ) (hd : ∀ n,(diagonal (d n)).trace=0)
    {V₀ : ℝ} (hV₀ : 0≤V₀) (hD : ∀ n,‖d n‖≤V₀)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ζ : G→M) (Z : ∀ n,Y[l n]→V[l n])
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (κ : ∀ n,Measure C[l n]) [∀ n,SFinite (κ n)] :
    let H := complexUnitaryHaar F
    let q n := ‖a n‖^2
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let ν' n := (ν n).withDensity (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))
    let r (n : ℕ) (x : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
    let N n := H.prod (((μ n).withDensity (r n)).prod ((ν' n).prod (κ n)))
    let P n := H.prod (((μ n).restrict (ginibreScalarWishartTube ρ)).prod
      (((ν' n).restrict (crossoverRetainedAngularChart eH)).prod (κ n)))
    let A (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d n i
    let G₀ n (u : G) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
    ∀ᶠ n in atTop,
      (∀ᵐ p : G×E[l n] ∂N n,p.2∈Cut n p.1 →
        p.2.1∈ginibreScalarWishartTube ρ ∧ p.2.2.1∈crossoverRetainedAngularChart eH) ∧
      (∀ᵐ p : G×E[l n] ∂P n,
        (∀ i,(p.2.1 i).IsHermitian) ∧ p.2.2.1∈A n ∧
          (p.2∈Cut n p.1 → IsUnit (G₀ n p.1 (z n) p.2) ∧ IsUnit (G₀ n p.1 (fun _ ↦ a n) p.2))) := by
  intro H q μ ν ν' r N P A Cut z G₀
  have hq (n : ℕ) : q n∈Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,by unfold q; linarith only [hBulk n]⟩
  have hAng := eventually_crossoverBulkRetained_heatSteps_lt l (sub_nonneg.mpr hδ₁)
    (sub_lt_self _ hδ) heH q hq ζ Z hChart b hb
  have hInv := eventually_crossoverBulkRetainedRadialCorrection_near_one_all_anchors_movingOffsets l hl hL
    a hδ hBulk d hd hV₀ (fun n ↦ by simpa only [l2_opNorm_diagonal] using hD n)
    (fun n ↦ (W n:ℝ)) (fun n ↦ Nat.cast_pos.mpr (hW n)) hRatio Z b hb₀ hb zero_lt_one
  let : IsProbabilityMeasure H := inferInstanceAs (IsProbabilityMeasure (complexUnitaryHaar F))
  let : ∀ n,IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    fun _ ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : ∀ n,IsProbabilityMeasure (μ n) := fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  let : ∀ n,SFinite (ν' n) := fun _ ↦ Measure.withDensity.instSFinite
  let : ∀ n,SFinite ((μ n).withDensity (r n)) := fun _ ↦ Measure.withDensity.instSFinite
  filter_upwards [hAng,hInv,hb.eventually_le_const hρ] with n hAngₙ hInvₙ hbρ
  have hSupp : ∀ᵐ y ∂ν' n,y∈crossoverRetainedAngularChart εU := by
    let S : Set Y[l n] := crossoverRetainedAngularChart εU
    have hS : MeasurableSet S := measurableSet_crossoverRetainedAngularChart εU
    rw [ae_iff]
    change ((ν n).withDensity (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))) Sᶜ=0
    rw [withDensity_apply _ hS.compl]
    refine setLIntegral_eq_zero hS.compl (fun y hy ↦ ?_)
    unfold crossoverBulkHardAngularLikelihood
    rw [indicator_of_notMem (show y∉crossoverRetainedAngularChart εU from hy),ENNReal.ofReal_zero]
    rfl
  have hAS : ∀ᵐ p : G×E[l n] ∂N n,p.2.2.1∈crossoverRetainedAngularChart εU :=
    (Measure.quasiMeasurePreserving_fst.comp
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae hSupp
  refine ⟨hAS.mono (fun p hp hKeep ↦ ⟨?_,hAngₙ p.1 p.2 hKeep hp⟩),?_⟩
  · intro i
    have hm := (crossoverBulkPhysicalChartSize_bounds (k:=k) (ginibreFrameCloseCoordinates p.2.2.2) p.2.1
      (crossoverCenterPhysicalAngularLog p.1 (Z n p.2.2.1)) i).2.1
    exact (hm.trans (hKeep.2 i)).trans hbρ
  · have hHerm : ∀ᵐ x ∂μ n,∀ i,(x i).IsHermitian := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval (μ:=fun _ : J[l n] ↦
        ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) i).quasiMeasurePreserving.ae
        (ae_ginibreScaledWishartLaw_isHermitian (W n:ℝ) (W n) (k+1))
    have hHerm' : ∀ᵐ p : G×E[l n] ∂P n,∀ i,(p.2.1 i).IsHermitian :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_mono Measure.restrict_le_self hHerm)
    have hAngular : ∀ᵐ y ∂(ν' n).restrict (crossoverRetainedAngularChart eH),y∈A n := by
      have hp₀ : ∀ᵐ y ∂(ν' n).restrict (crossoverRetainedAngularChart eH),ginibreOrderedFinProduct y=1 :=
        ae_mono Measure.restrict_le_self ((withDensity_absolutelyContinuous (ν n) _).ae_le
          (ae_ginibreSpectralHeatBridge_product_one _ _ _))
      filter_upwards [ae_restrict_mem (measurableSet_crossoverRetainedAngularChart eH),hp₀] with y hy hh
      exact ⟨fun i ↦ (hy i).trans_le heHS,hh⟩
    have hAngular' : ∀ᵐ p : G×E[l n] ∂P n,p.2.2.1∈A n :=
      (Measure.quasiMeasurePreserving_fst.comp
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)).ae hAngular
    filter_upwards [hHerm',hAngular'] with p he ha
    exact ⟨he,ha,fun hp ↦ ⟨(hInvₙ p.1 p.2 hp).1,(hInvₙ p.1 p.2 hp).2.1⟩⟩

set_option maxHeartbeats 4800000 in
theorem eventually_crossoverBulkRawSchurMark_clipping_support
    {δ τ εU ρ eH eS : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (hρ : 0<ρ) (heH : 0<eH) (heHU : eH≤εU) (heHS : eH≤eS)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hL : ∀ n,3≤l n+1) (hW : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (a : ℕ→ℂ) (hBulk : ∀ n,δ≤1-‖a n‖^2) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ζ : G→M) (Z : ∀ n,Y[l n]→V[l n])
    (hChart : CrossoverBulkCompactChartData (k+1) l (fun n ↦ ‖a n‖^2) εU ζ Z)
    (b : ℕ→ℝ) (hb₀ : ∀ n,0≤b n) (hb : Tendsto b atTop (𝓝 0))
    (κ : ∀ n,Measure C[l n]) [∀ n,SFinite (κ n)] :
    let H := complexUnitaryHaar F
    let q n := ‖a n‖^2
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let ν' n := (ν n).withDensity (crossoverBulkHardAngularLikelihood εU (t n) (W n) (q n) ζ (Z n))
    let r (n : ℕ) (x : R[l n]) := ENNReal.ofReal (Real.exp (crossoverBulkShiftedScalarFirstTrace (a n) x).re)
    let N n := H.prod (((μ n).withDensity (r n)).prod ((ν' n).prod (κ n)))
    let P n := H.prod (((μ n).restrict (ginibreScalarWishartTube ρ)).prod
      (((ν' n).restrict (crossoverRetainedAngularChart eH)).prod (κ n)))
    let A (n : ℕ) : Set Y[l n] := {y | (∀ i,ginibreAngularStepEnergy (y i)<eS) ∧ ginibreOrderedFinProduct y=1}
    let Cut n (u : G) := crossoverBulkRetainedNormalizedChart (fun _ : Y[l n] ↦ u) (Z n) (b n)
    let z (n : ℕ) (i : F) := a n+(((Real.sqrt ((l n+1:ℝ)*W n))⁻¹:ℝ):ℂ)*d i
    let G₀ n (u : G) := crossoverBulkPhysicalShiftedRadialDeterminant (fun _ : Y[l n] ↦ u) (Z n) (a n)
    ∀ᶠ n in atTop,
      (∀ᵐ p : G×E[l n] ∂N n,p.2∈Cut n p.1 →
        p.2.1∈ginibreScalarWishartTube ρ ∧ p.2.2.1∈crossoverRetainedAngularChart eH) ∧
      (∀ᵐ p : G×E[l n] ∂P n,
        (∀ i,(p.2.1 i).IsHermitian) ∧ p.2.2.1∈A n ∧
          (p.2∈Cut n p.1 → IsUnit (G₀ n p.1 (z n) p.2) ∧ IsUnit (G₀ n p.1 (fun _ ↦ a n) p.2))) :=
  eventually_crossoverBulkRawSchurMark_clipping_support_movingOffsets hδ hδ₁ hρ heH heHU heHS l W hl hL hW hRatio a hBulk (fun _ ↦ d) (fun _ ↦ hd)
    (norm_nonneg _) (fun _ ↦ le_rfl) t ht ζ Z hChart b hb₀ hb κ

end NHBandPoisson
