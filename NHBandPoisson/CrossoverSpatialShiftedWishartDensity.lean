module

public import NHBandPoisson.GinibreComplexRadialExpectation
public import NHBandPoisson.GinibreFiniteProductDensity

/-! The shifted Wishart product density applies to tests of the
whole radial field, including coupled radial and angular defects. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal ComplexOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => HermitianMatrixCoordinates k

set_option maxHeartbeats 4400000 in
theorem lintegral_pi_shiftedGinibreScaledWishartLaw_eq_density (k n L : ℕ) {w : ℝ} (hw : 0 < w)
    (Δ : M[k]) (hΔ : Δ.IsHermitian) (f : (Fin L → M[k]) → ℝ≥0∞) (hf : Measurable f) :
    let b := hermitianMatrixReadout Δ
    (∫⁻ R, f R ∂Measure.pi (fun _ : Fin L =>
      (ginibreScaledWishartLaw w (k+n) k).map (fun R => R-Δ))) =
      (ginibreScaledWishartDensityConstant w k n)^L *
        ∫⁻ x : Fin L → H[k], (∏ i, ginibreScaledWishartWeight w n (x i+b)) *
          f (fun i => hermitianMatrixOfCoordinates (x i)) := by
  intro b
  let C := ginibreScaledWishartDensityConstant w k n
  let g := ginibreScaledWishartWeight (k := k) w n
  let A := @hermitianMatrixOfCoordinates k
  let h (x : H[k]) := C*g x
  let S (R : M[k]) := R-Δ
  let inc (x : Fin L → H[k]) : Fin L → M[k] := fun i => S (A (x i))
  let add (x : Fin L → H[k]) : Fin L → H[k] := fun i => x i+b
  have hA : Measurable A := (continuous_hermitianMatrixOfCoordinates k).measurable
  have hS : Measurable S := (continuous_id.sub continuous_const).measurable
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w (k+n) k) :=
    (Measure.isProbabilityMeasure_map_iff (μ := complexWishartLaw (k+n) k)
      (measurable_const_smul w⁻¹).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ((ginibreScaledWishartLaw w (k+n) k).map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  let _ : ∀ _ : Fin L, SigmaFinite ((ginibreScaledWishartLaw w (k+n) k).map S) :=
    fun _ => inferInstance
  have hSig : SigmaFinite ((volume : Measure H[k]).withDensity h) :=
    SigmaFinite.withDensity_of_ne_top' fun x => by
      apply ENNReal.mul_ne_top (ginibreScaledWishartDensityConstant_ne_top w k n)
      dsimp only [g, ginibreScaledWishartWeight]
      split_ifs <;> simp
  have hAdd : MeasurePreserving add volume volume :=
    @volume_preserving_pi (Fin L) _ (fun _ => H[k]) (fun _ => H[k]) _ _
      (fun _ => inferInstance) _ fun _ =>
      (measurePreserving_add_right (volume : Measure (Fin k → ℝ)) b.1).prod
        (measurePreserving_add_right (volume : Measure (FlagLowerEntry k → ℂ)) b.2)
  have hOne : MeasurePreserving (S ∘ A) (volume.withDensity h)
      ((ginibreScaledWishartLaw w (k+n) k).map S) := by
    refine ⟨hS.comp hA,?_⟩
    rw [ginibreScaledWishartLaw_eq_map_density w hw k n, Measure.map_map hS hA]
  have hPi : MeasurePreserving inc (Measure.pi (fun _ : Fin L => (volume : Measure H[k]).withDensity h))
      (Measure.pi (fun _ : Fin L => (ginibreScaledWishartLaw w (k+n) k).map S)) :=
    measurePreserving_pi _ _ fun _ => hOne
  have hg : Measurable g := measurable_ginibreScaledWishartWeight w k n
  have hh : Measurable h := measurable_const.mul hg
  let F (x : Fin L → H[k]) := (∏ i, g (x i))*f (inc x)
  have hF : Measurable F :=
    (Finset.measurable_fun_prod _ fun i _ => hg.comp (measurable_pi_apply i)).mul (hf.comp hPi.measurable)
  have hCancel (x : H[k]) : S (A (x+b)) = A x := by
    have he := (hermitianMatrixOfCoordinatesLinear k).map_add x b
    change A (x+b) = A x + A b at he
    rw [he, show A b = Δ from hermitianMatrixOfCoordinates_readout _ hΔ]
    exact add_sub_cancel_right _ _
  have hDensity := @pi_withDensity_eq_withDensity_fin L H[k] _ (fun _ => volume)
    (fun _ => inferInstance) (fun _ => h) (fun _ => hSig) (fun _ => hh)
  have hProd : Measurable (fun x : Fin L → H[k] => ∏ i, h (x i)) :=
    Finset.measurable_fun_prod _ (fun i _ => hh.comp (measurable_pi_apply i))
  have hPull : Measurable (fun x : Fin L → H[k] => f (inc x)) := hf.comp hPi.measurable
  rw [← hPi.lintegral_comp hf, hDensity]
  calc
    _ = ∫⁻ x : Fin L → H[k], (∏ i, h (x i)) * f (inc x) :=
      lintegral_withDensity_eq_lintegral_mul (Measure.pi (fun _ : Fin L => volume)) hProd hPull
    _ = ∫⁻ x : Fin L → H[k], C^L * F x := by
      apply lintegral_congr
      intro x
      simp only [h, F, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_assoc]
    _ = C^L*(∫⁻ x : Fin L → H[k], F x) := lintegral_const_mul _ hF
    _ = _ := by
      rw [← hAdd.lintegral_comp hF]
      congr 1
      apply lintegral_congr
      intro x
      have he : inc (add x) = fun i => A (x i) := funext fun i => hCancel (x i)
      change (∏ i, g (x i+b))*f (inc (add x)) = _
      rw [he]


def crossoverSpatialRadialProductCone (k L : ℕ) : Set (Fin L → H[k]) :=
  Set.univ.pi (fun _ => ginibreRadialCone k 0)

theorem measurableSet_crossoverSpatialRadialProductCone (k L : ℕ) :
    MeasurableSet (crossoverSpatialRadialProductCone k L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_ginibreRadialCone k 0

theorem posDef_of_mem_crossoverSpatialRadialProductCone {k L : ℕ} {x : Fin L → H[k]}
    (hx : x ∈ crossoverSpatialRadialProductCone k L) (i : Fin L) :
    (hermitianMatrixOfCoordinates (x i)).PosDef := by
  have hi : x i ∈ ginibreRadialCone k 0 := hx i (by simp)
  simpa only [ginibreRadialCone, Set.mem_ofPred_eq, zero_smul, sub_zero] using hi

set_option maxHeartbeats 4400000 in
theorem lintegral_crossoverSpatialShiftedDetMajorant_le (k n L : ℕ) {w : ℝ} (hw : 0 < w)
    (e : ℝ) (f : (Fin L → M[k]) → ℝ≥0∞) (hf : Measurable f) :
    let Δ := ((e^2 : ℝ) : ℂ) • (1 : M[k])
    let R (x : Fin L → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
    (ginibreScaledWishartDensityConstant w k n)^L *
      (∫⁻ x in crossoverSpatialRadialProductCone k L,
        ENNReal.ofReal (Real.exp (-w * ∑ i, (R x i).trace.re)) *
          ENNReal.ofReal (∏ i, (R x i+Δ).det.re^n) * f (R x)) ≤
    ENNReal.ofReal (Real.exp ((L:ℝ)*w*(k:ℝ)*e^2)) *
      ∫⁻ R, f R ∂Measure.pi (fun _ : Fin L =>
        (ginibreScaledWishartLaw w (k+n) k).map (fun A => A-Δ)) := by
  classical
  intro Δ R
  let b := hermitianMatrixReadout Δ
  let C := (ginibreScaledWishartDensityConstant w k n)^L
  let T := ENNReal.ofReal (Real.exp ((L:ℝ)*w*(k:ℝ)*e^2))
  let g (x : Fin L → H[k]) := (∏ i, ginibreScaledWishartWeight w n (x i+b))*f (R x)
  have hΔ : Δ.PosSemidef := Matrix.PosSemidef.one.smul
    (Complex.nonneg_iff.mpr ⟨sq_nonneg e, rfl⟩)
  have hTrace : Δ.trace.re = (k:ℝ)*e^2 := by
    unfold Δ
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    change (Complex.ofReal (e^2) * Complex.ofReal (k:ℝ)).re = _
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hDen := lintegral_pi_shiftedGinibreScaledWishartLaw_eq_density k n L hw Δ hΔ.isHermitian f hf
  change _ = C*(∫⁻ x, g x) at hDen
  rw [hDen, mul_left_comm]
  apply mul_le_mul' le_rfl
  rw [← lintegral_const_mul' T g ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_crossoverSpatialRadialProductCone k L) ?_).trans
    (setLIntegral_le_lintegral _ _)
  intro x hx
  have hRead (i : Fin L) : hermitianMatrixOfCoordinates (x i+b) = R x i+Δ := by
    rw [show hermitianMatrixOfCoordinates (x i+b) =
      hermitianMatrixOfCoordinates (x i)+hermitianMatrixOfCoordinates b from
        (hermitianMatrixOfCoordinatesLinear k).map_add (x i) b,
      hermitianMatrixOfCoordinates_readout _ hΔ.isHermitian]
  have hPos (i : Fin L) : (R x i+Δ).PosDef :=
    (posDef_of_mem_crossoverSpatialRadialProductCone hx i).add_posSemidef hΔ
  have hDet (i : Fin L) : 0 ≤ (R x i+Δ).det.re^n :=
    pow_nonneg (Complex.nonneg_iff.mp (hPos i).posSemidef.det_nonneg).1 _
  have hSite (i : Fin L) :
      ENNReal.ofReal (Real.exp (-w*(R x i).trace.re)) * ENNReal.ofReal ((R x i+Δ).det.re^n) =
        ENNReal.ofReal (Real.exp (w*(k:ℝ)*e^2))*ginibreScaledWishartWeight w n (x i+b) := by
    have hA : (hermitianMatrixOfCoordinates (x i+b)).PosDef := hRead i ▸ hPos i
    unfold ginibreScaledWishartWeight
    dsimp only
    rw [ite_eq_left hA, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), hRead, Matrix.trace_add, Complex.add_re, hTrace,
      ← mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hProd : (∏ i : Fin L,
      ENNReal.ofReal (Real.exp (-w*(R x i).trace.re)) * ENNReal.ofReal ((R x i+Δ).det.re^n)) =
      ∏ i : Fin L, ENNReal.ofReal (Real.exp (w*(k:ℝ)*e^2)) * ginibreScaledWishartWeight w n (x i+b) :=
    Finset.prod_congr rfl fun i _ => hSite i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hDet i)] at hProd
  unfold T g
  rw [show (L:ℝ)*w*(k:ℝ)*e^2 = (L:ℝ)*(w*(k:ℝ)*e^2) by ring, ← mul_assoc, ← hProd]

end NHBandPoisson
