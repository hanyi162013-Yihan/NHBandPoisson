module

public import NHBandPoisson.CrossoverBulkIntegratedContourSector
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! The signed contour sectors are measurable in all the variables
of the finite positive and angular Haar coarea. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "Y" => J→ComplexUnitary F
local notation "S" => FlagLowerEntry (k+1)→ℂ
local notation "P" => Fin l→HermitianMatrixCoordinates (k+1)
local notation "X" => P×(S×Y)
local notation "Node" => F×F→Fin ((k+1)*(k+1)+1)

theorem measurable_crossoverRadialContourGridWeight {k p : ℕ} (w : ℝ) (n : ℕ)
    (t : Fin k×Fin k→Fin (p+1)) :
    Measurable (crossoverRadialContourGridWeight w n · t) := by
  let A := Matrix (Fin k) (Fin k) ℂ
  let g := crossoverRadialGridBasis t
  let μ := ginibreScaledWishartLaw w k k
  let ν := ginibreScaledWishartLaw w (k+n) k
  let _ : IsProbabilityMeasure μ := by
    unfold μ ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν := by
    unfold ν ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable).mpr inferInstance
  have hg : Continuous g := (differentiable_crossoverRadialGridBasis t).continuous
  have h₁ : Continuous (fun x : A×A ↦ (x.2+x.1).det^n*g x.2) :=
    ((continuous_snd.add continuous_fst).matrix_det.pow n).mul (hg.comp continuous_snd)
  have h₂ : Continuous (fun x : A×A ↦ g (x.2-x.1)) := hg.comp (continuous_snd.sub continuous_fst)
  have h₃ : Continuous (fun x : A ↦ Complex.exp (-(w:ℂ)*x.trace)) :=
    Complex.continuous_exp.comp (continuous_id.matrix_trace.const_mul _)
  unfold crossoverRadialContourGridWeight ginibreNormalizedRadialTest
  exact ((measurable_const (a:=(ginibreWishartTiltMass w k n).toReal⁻¹)).smul (h₃.measurable.mul
    (h₁.measurable.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable)).sub
    (h₂.measurable.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

set_option maxHeartbeats 6200000 in
theorem measurable_crossoverBulkHaarPhysicalContourMark (n : ℕ) (a : ℂ)
    (ε : ℝ) (d : F→ℂ) (g R₀ : Finset J) :
    Measurable (fun x : X ↦ crossoverBulkHaarPhysicalContourMark n a ε d g R₀ x.1 x.2.1 x.2.2) := by
  classical
  let W : ℝ := (k+1+n:ℕ)
  let z (i : F) := a+(ε:ℂ)*d i
  let U (x : X) := x.2.2
  let B (x : X) := crossoverSourcePositiveHaarChartBack x.1
  let C (x : X) := schurFlagUpperOfSpectral (fun i ↦ (ε:ℂ)*d i) x.2.1
  let M₀ (x : X) := a • (1:M)+(ε:ℂ) • ((ε:ℂ)⁻¹ • C x)
  let T (x : X) : J→M := fun _ ↦ M₀ x
  let Q (x : X) := crossoverSpatialPhysicalAmplitudeFrame (B x)
  let N (x : X) := crossoverSpatialPhysicalComplement (B x)
  let Ξ (x : X) (i : J) := ginibreRingRadialShift z (U x) i
  let μ := Measure.pi (crossoverBulkMixedRadialLaw (k:=k) W n g)
  have hU : Measurable U := measurable_snd.comp measurable_snd
  have hB : Measurable B := measurable_crossoverSourcePositiveHaarChartBack.comp measurable_fst
  have hC : Measurable C := continuous_schurFlagUpperOfSpectral.measurable.comp
    (measurable_const.prodMk (measurable_fst.comp measurable_snd))
  have hT : Measurable T := measurable_pi_iff.mpr fun _ ↦
    measurable_const.add ((measurable_const (a:=(ε:ℂ))).smul
      ((measurable_const (a:=(ε:ℂ)⁻¹)).smul hC))
  have hQ : Measurable Q := measurable_crossoverSpatialPhysicalAmplitudeFrame.comp hB
  have hN : Measurable N := measurable_crossoverSpatialPhysicalComplement.comp hB
  have hΞ (i : J) : Measurable (fun x ↦ Ξ x i) := (measurable_ginibreRingRadialShift z i).comp hU
  have hPref (i : J) : Measurable (fun x : X ↦ crossoverBulkRegularRadialSitePrefactor W n z (U x) i) := by
    have hΓ : Continuous (fun y : Y ↦ ginibreRingRadialAngularFactor y i) :=
      (continuous_ginibreRingAngularLower i).matrix_mul (continuous_subtype_val.comp (continuous_apply i))
    unfold crossoverBulkRegularRadialSitePrefactor
    exact (measurable_const.mul ((hΓ.matrix_det.measurable.comp hU).pow_const n)).mul
      (Complex.continuous_exp.measurable.comp ((continuous_id.matrix_trace.measurable.comp (hΞ i)).const_mul _))
  unfold crossoverBulkHaarPhysicalContourMark crossoverBulkMixedContourSector
  apply Measurable.mul
  · exact Finset.measurable_fun_prod _ fun i _ ↦ hPref i
  apply Finset.measurable_fun_sum
  intro t _
  apply Measurable.mul
  · exact Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_crossoverRadialContourGridWeight W n (t i)).comp (hΞ i.val)
  let read (x : X×(J→M)) : J→M := crossoverBulkMixedRadialReadout g R₀ (Ξ x.1) t x.2
  have hRead : Measurable read := by
    apply measurable_pi_iff.mpr
    intro i
    unfold read crossoverBulkMixedRadialReadout
    split_ifs
    · exact measurable_const
    · exact ((measurable_pi_apply i).comp measurable_snd).sub ((hΞ i).comp measurable_fst)
    · exact (measurable_pi_apply i).comp measurable_snd
  let pack (x : X×(J→M)) := ((Q x.1,N x.1),(T x.1,(read x,U x.1)))
  have hPack : Measurable pack := ((hQ.comp measurable_fst).prodMk (hN.comp measurable_fst)).prodMk
    ((hT.comp measurable_fst).prodMk (hRead.prodMk (hU.comp measurable_fst)))
  have hSpec := (measurable_ginibreRingSpatialSpecialRadialFactor_joint (k:=k) (l:=l) z 0 ε).comp hPack
  have hOrd (i : J) : Measurable (fun x : X×(J→M) ↦ ginibreRingOrdinaryRedistributedFactor z x.2 (U x.1) i^n) :=
    ((continuous_ginibreRingOrdinaryRedistributedFactor z i).measurable.comp
      (measurable_snd.prodMk (hU.comp measurable_fst))).pow_const n
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hSpec' : Measurable (fun x : X×(J→M) ↦
      ginibreRingSpatialSpecialRadialFactor z (T x.1) 0 ε (Q x.1) (N x.1) (read x) (U x.1)) := by
    simpa only [Function.comp_def,pack] using hSpec
  have hi : Measurable (fun x : X×(J→M) ↦
      ginibreRingSpatialSpecialRadialFactor z (T x.1) 0 ε (Q x.1) (N x.1) (read x) (U x.1)*
      ∏ i∈Finset.univ \ g, ginibreRingOrdinaryRedistributedFactor z x.2 (U x.1) i^n) :=
    hSpec'.mul (Finset.measurable_fun_prod _ fun i _ ↦ hOrd i)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable

theorem measurable_crossoverBulkPositiveSchurWeight (W : ℕ) (a : ℂ) (z : F→ℂ) :
    Measurable (fun x : P×S ↦ crossoverSourcePositiveTranslatedHaarWeight W a
      (schurFlagUpperOfSpectral z x.2) x.1) := by
  let u (x : P×S) := crossoverSourcePositiveHaarChartBack x.1
  have hu : Measurable u := measurable_crossoverSourcePositiveHaarChartBack.comp measurable_fst
  have hC : Measurable (fun x : P×S ↦ a • (1:M)+schurFlagUpperOfSpectral z x.2) :=
    measurable_const.add (continuous_schurFlagUpperOfSpectral.measurable.comp
      (measurable_const.prodMk measurable_snd))
  have hF := measurable_ginibreRingPhysicalSchurCost (k:=k) (l:=l)
  unfold crossoverSourcePositiveTranslatedHaarWeight crossoverSourcePositiveTranslatedWeight
  exact ((measurable_crossoverPositiveClosedHaarWeight W (‖a‖^2)).comp measurable_fst).mul
    ((((hF.comp (hu.prodMk hC)).sub ((hF.comp (hu.prodMk measurable_const)).const_mul (‖a‖^2))).const_mul
      (-(W:ℝ))).exp.ennreal_ofReal)

end NHBandPoisson
