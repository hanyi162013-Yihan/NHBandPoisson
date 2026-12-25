module

public import NHBandPoisson.CrossoverPositiveDefectRetainedField

/-! Completing the Gaussian chart preserves a measurable insertion on
the retained positive coordinates. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix WithLp
open scoped ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 8000000 in
theorem lintegral_crossoverPositiveDefectRetainedWeight_completed_marked (k n : ℕ)
    (D : Finset (Fin (n+1))) (q c ε : ℝ) {W : ℝ} (hW : 0 < W)
    (M : (Fin (n+1) → X[k]) → ℝ≥0∞) (hM : Measurable M) :
    let E := insert (Fin.last n) D
    let I := crossoverPositiveRegularEdges E
    let G := {i : Fin (n+1) // i ∉ E}
    let A := crossoverPositiveDefectPrecision k q c E
    let F := ginibreAdjacentSumOn I (finRotate (n+1))
      (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
    let H (x : Fin (n+1) × K[k] → ℝ) := ∑ i ∈ Eᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p*x (i,p)
    (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card * Fintype.card K[k]) *
      ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G *
        ∫⁻ y, crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
          M (crossoverPositiveRetainedField E y)) =
      ∫⁻ x : Fin (n+1) × K[k] → ℝ,
        ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x))) *
          M (crossoverOpenFrameGaussianField (crossoverRetainedSiteProjection E (toLp 2 x))) := by
  intro E I G A F H
  let J := Fin (n+1)
  let K := K[k]
  let X := X[k]
  let V := EuclideanSpace ℝ (J × K)
  let P (y : G → K → ℝ) (i : G) := ginibreHermitianTangentOfComponents (y i)
  let b (y : G → K → ℝ) := crossoverPositiveDefectZeroExtend (k := k) E y
  let T (y : G → K → ℝ) := ∑ i : G, ∑ p : K, crossoverPositiveDefectHaarCharacter k p*y i p
  let f (y : G → X) := crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
    M (crossoverPositiveRetainedField E y)
  let M₀ (y : G → K → ℝ) := M (crossoverPositiveRetainedField E (P y))
  let g (y : G → K → ℝ) := ENNReal.ofReal (Real.exp (-W*(b y ⬝ᵥ A *ᵥ b y)))
  let L (y : G → K → ℝ) := ENNReal.ofReal (Real.exp (T y - W*F (toLp 2 (b y))))
  have hb : Measurable b := measurable_crossoverPositiveDefectZeroExtend E
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap (finRotate (n+1)) i).continuous.measurable)
  have hT : Measurable T := by unfold T; fun_prop
  have hR := hF.comp ((PiLp.continuous_toLp 2 (fun _ : J × K ↦ ℝ)).measurable.comp hb)
  have hL : Measurable L := (Real.continuous_exp.measurable.comp (hT.sub (hR.const_mul W))).ennreal_ofReal
  have hVol : MeasurePreserving P (volume : Measure (G → K → ℝ))
      ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G • (volume : Measure (G → X))) := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_ginibreHermitianTangentOfComponents.comp
      (measurable_pi_apply i),?_⟩
    exact volume_map_ginibreHermitianTangentOfComponents_pi k G
  have hMf := hM.comp (measurable_crossoverPositiveRetainedField E)
  have hM₀ : Measurable M₀ := hMf.comp hVol.measurable
  have hf : Measurable f := (measurable_crossoverPositiveDefectRetainedWeight D q c ε W).mul hMf
  have hPhys (y : G → K → ℝ) : f (P y) = g y*(L y*M₀ y) := by
    change _ * M₀ y = _
    rw [← mul_assoc]
    apply congrArg (· * M₀ y)
    have hComp : (fun i : G ↦ ginibreHermitianTangentComponent (P y i)) = y := by
      funext i p
      exact ginibreHermitianTangentComponent_ofComponents (y i) p
    have hHaar : (∑ i : G, ginibreFrameHaarLogDensity (P y i)) = T y := by
      unfold P T
      exact Finset.sum_congr rfl fun i _ ↦ (sum_crossoverPositiveDefectHaarCharacter (y i)).symm
    unfold crossoverPositiveDefectRetainedWeight
    dsimp only
    rw [hComp,hHaar]
    change ENNReal.ofReal (Real.exp (T y-W*(b y ⬝ᵥ A *ᵥ b y)-W*F (toLp 2 (b y)))) = _
    unfold g L
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  have hInt := hVol.lintegral_comp hf
  rw [lintegral_smul_measure] at hInt
  change (∫⁻ y : G → K → ℝ, f (P y)) =
    (ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G * (∫⁻ z : G → X, f z) at hInt
  simp_rw [hPhys] at hInt
  rw [← hInt,← lintegral_crossoverPositiveDefectPrecision_completed_marked E q c hW
    (fun y ↦ L y*M₀ y) (hL.mul hM₀)]
  apply lintegral_congr
  intro x
  let y (i : G) (p : K) := x (i.val,p)
  have hHF : T y=H x := by
    let e : G ≃ (Eᶜ : Finset J) := Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)
    let g (i : J) := ∑ p : K, crossoverPositiveDefectHaarCharacter k p*x (i,p)
    exact (Fintype.sum_equiv e (fun i : G ↦ g i.val) (fun i : (Eᶜ : Finset J) ↦ g i.val)
      (fun _ ↦ rfl)).trans (Finset.sum_attach _ g)
  have hFR : F (toLp 2 (b y))=F (toLp 2 x) :=
    ginibreAdjacentSumOn_eq_on_positiveRegularEdges k (n+1) E _ _ _ (by
      intro i hi p
      simp only [b,crossoverPositiveDefectZeroExtend,dite_eq_right hi,y])
  change ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))*(L y*M₀ y) = _
  rw [← mul_assoc,crossoverOpenFrameGaussianField_retainedSiteProjection]
  change _ * M₀ y = _ * M₀ y
  apply congrArg (· * M₀ y)
  unfold L
  rw [hHF,hFR,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring

end NHBandPoisson
