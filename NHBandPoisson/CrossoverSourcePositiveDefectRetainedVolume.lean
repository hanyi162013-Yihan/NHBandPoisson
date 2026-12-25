module

public import NHBandPoisson.CrossoverPositiveDefectRetainedVolume
public import NHBandPoisson.CrossoverSourcePositiveDefectRetainedQuartic

/-! Quadratic completion of the retained source volume uses the same
Jacobian as the scalar chart, and the zero mask only lowers the quartic. -/

@[expose] public noncomputable section

open Matrix MeasureTheory WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "G[" n "," D "]" => {i : Fin (n+1) // i ∉ insert (Fin.last n) D}

set_option maxHeartbeats 8000000 in
theorem lintegral_crossoverPositiveDefectRetainedWeight_completed_with_mark (k n : ℕ)
    (D : Finset (Fin (n+1))) (q c ε : ℝ) {W : ℝ} (hW : 0 < W)
    (mark : EuclideanSpace ℝ (Fin (n+1) × K[k]) → ℝ≥0∞) (hMark : Measurable mark) :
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
          mark (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (y i))))) =
      ∫⁻ x : Fin (n+1) × K[k] → ℝ,
        ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x))) *
          mark (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p)))) := by
  intro E I G A F H
  let J := Fin (n+1)
  let K := K[k]
  let X := X[k]
  let V := EuclideanSpace ℝ (J × K)
  let P (y : G → K → ℝ) (i : G) := ginibreHermitianTangentOfComponents (y i)
  let b (y : G → K → ℝ) := crossoverPositiveDefectZeroExtend (k := k) E y
  let T (y : G → K → ℝ) := ∑ i : G, ∑ p : K, crossoverPositiveDefectHaarCharacter k p*y i p
  let f (y : G → X) := crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
    mark (toLp 2 (b (fun i ↦ ginibreHermitianTangentComponent (y i))))
  let g (y : G → K → ℝ) := ENNReal.ofReal (Real.exp (-W*(b y ⬝ᵥ A *ᵥ b y)))
  let L (y : G → K → ℝ) := ENNReal.ofReal (Real.exp (T y - W*F (toLp 2 (b y)))) * mark (toLp 2 (b y))
  have hb : Measurable b := measurable_crossoverPositiveDefectZeroExtend E
  have hB : Measurable (fun y : G → K → ℝ ↦ toLp 2 (b y)) :=
    (PiLp.continuous_toLp 2 (fun _ : J × K ↦ ℝ)).measurable.comp hb
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap (finRotate (n+1)) i).continuous.measurable)
  have hT : Measurable T := by unfold T; fun_prop
  have hR := hF.comp hB
  have hL : Measurable L := ((Real.continuous_exp.measurable.comp
    (hT.sub (hR.const_mul W))).ennreal_ofReal).mul (hMark.comp hB)
  have hVol : MeasurePreserving P (volume : Measure (G → K → ℝ))
      ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G • (volume : Measure (G → X))) := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_ginibreHermitianTangentOfComponents.comp
      (measurable_pi_apply i),?_⟩
    exact volume_map_ginibreHermitianTangentOfComponents_pi k G
  have hCoord : Measurable (fun y : G → X ↦ fun i : G ↦ ginibreHermitianTangentComponent (y i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun p ↦
      (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable.comp
        (measurable_pi_apply i)
  have hf : Measurable f := (measurable_crossoverPositiveDefectRetainedWeight D q c ε W).mul
    (hMark.comp (hB.comp hCoord))
  have hPhys (y : G → K → ℝ) : f (P y) = g y*L y := by
    have hComp : (fun i : G ↦ ginibreHermitianTangentComponent (P y i)) = y := by
      funext i p
      exact ginibreHermitianTangentComponent_ofComponents (y i) p
    have hHaar : (∑ i : G, ginibreFrameHaarLogDensity (P y i)) = T y := by
      unfold P T
      exact Finset.sum_congr rfl fun i _ ↦ (sum_crossoverPositiveDefectHaarCharacter (y i)).symm
    unfold f crossoverPositiveDefectRetainedWeight
    dsimp only
    rw [hComp,hHaar]
    change ENNReal.ofReal (Real.exp (T y-W*(b y ⬝ᵥ A *ᵥ b y)-W*F (toLp 2 (b y)))) *
      mark (toLp 2 (b y)) = _
    unfold g L
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 3
    ring
  have hInt := hVol.lintegral_comp hf
  rw [lintegral_smul_measure] at hInt
  change (∫⁻ y : G → K → ℝ, f (P y)) =
    (ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G * (∫⁻ z : G → X, f z) at hInt
  simp_rw [hPhys] at hInt
  rw [← hInt,← lintegral_crossoverPositiveDefectPrecision_completed_marked E q c hW L hL]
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
  change ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))*L y = _
  unfold L
  rw [hHF,hFR,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 3
  ring

def crossoverSourcePositiveDefectRetainedShiftWeight {k n : ℕ} (D : Finset (Fin (n+1)))
    (q c ε W T : ℝ) (y : G[n,D] → X[k]) : ℝ≥0∞ :=
  let b := crossoverPositiveDefectZeroExtend (insert (Fin.last n) D)
    (fun i ↦ ginibreHermitianTangentComponent (y i))
  crossoverPositiveDefectRetainedWeight D q c ε W y*
    ENNReal.ofReal (Real.exp (T*W*crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 b)))

theorem measurable_crossoverSourcePositiveDefectRetainedShiftWeight {k n : ℕ} (D : Finset (Fin (n+1)))
    (q c ε W T : ℝ) : Measurable (crossoverSourcePositiveDefectRetainedShiftWeight (k := k) D q c ε W T) := by
  let E := insert (Fin.last n) D
  have hB : Measurable (fun y : G[n,D]→X[k] ↦ crossoverPositiveDefectZeroExtend E
      (fun i ↦ ginibreHermitianTangentComponent (y i))) :=
    (measurable_crossoverPositiveDefectZeroExtend E).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun p ↦
        (ginibreHermitianTangentComponentLinear p).toContinuousLinearMap.continuous.measurable.comp
          (measurable_pi_apply i))
  have hV := (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) × K[k] ↦ ℝ)).measurable.comp hB
  exact (measurable_crossoverPositiveDefectRetainedWeight D q c ε W).mul
    ((((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.comp hV).const_mul _).exp.ennreal_ofReal)

theorem crossoverSourcePositiveDefectClippedQuartic_mask_le {k n : ℕ} (E : Finset (Fin n))
    (ε : ℝ) (x : Fin n × K[k]→ℝ) :
    crossoverSourcePositiveDefectClippedQuartic ε
      (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p))))≤
      crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 x) := by
  unfold crossoverSourcePositiveDefectClippedQuartic
  refine Finset.sum_le_sum fun p _ ↦ ?_
  obtain ⟨i,p⟩ := p
  by_cases hi : i∈E
  · change min ((crossoverPositiveDefectZeroExtend E (fun j p ↦ x (j.val,p)) (i,p))^4)
      (ε^2*(crossoverPositiveDefectZeroExtend E (fun j p ↦ x (j.val,p)) (i,p))^2) ≤ min ((x (i,p))^4) (ε^2*(x (i,p))^2)
    rw [show crossoverPositiveDefectZeroExtend E (fun j p ↦ x (j.val,p)) (i,p)=0 by
      simp [crossoverPositiveDefectZeroExtend,hi]]
    simp only [zero_pow (by decide : (4:ℕ)≠0),zero_pow (by decide : (2:ℕ)≠0),mul_zero,min_self]
    exact le_min (by positivity) (by positivity)
  · simp [crossoverPositiveDefectZeroExtend,hi]

set_option maxHeartbeats 8800000 in
theorem lintegral_crossoverSourcePositiveDefectRetainedShiftWeight_completed_le (k n : ℕ)
    (D : Finset (Fin (n+1))) (q c ε : ℝ) {W T : ℝ} (hW : 0<W) (hT : 0≤T) :
    let E := insert (Fin.last n) D
    let I := crossoverPositiveRegularEdges E
    let A := crossoverPositiveDefectPrecision k q c E
    let F := ginibreAdjacentSumOn I (finRotate (n+1))
      (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
    let Q := crossoverSourcePositiveDefectClippedQuartic ε
    let H (x : Fin (n+1) × K[k]→ℝ) := ∑ i ∈ Eᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p*x (i,p)
    (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card * Fintype.card K[k]) *
      ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G[n,D] *
        ∫⁻ y, crossoverSourcePositiveDefectRetainedShiftWeight (k := k) D q c ε W T y) ≤
      ∫⁻ x : Fin (n+1) × K[k]→ℝ,
        ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+T*W*Q (toLp 2 x))) := by
  intro E I A F Q H
  let M (z : EuclideanSpace ℝ (Fin (n+1) × K[k])) := ENNReal.ofReal (Real.exp (T*W*Q z))
  have hM : Measurable M := (((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _).exp).ennreal_ofReal
  have h := lintegral_crossoverPositiveDefectRetainedWeight_completed_with_mark k n D q c ε hW M hM
  dsimp only at h
  unfold crossoverSourcePositiveDefectRetainedShiftWeight
  change (ENNReal.ofReal (Real.sqrt (Real.pi/W)))^(E.card * Fintype.card K[k]) *
    ((ginibreFrobeniusCoordinateVolumeFactor (k+1))^Fintype.card G[n,D] *
      ∫⁻ y, crossoverPositiveDefectRetainedWeight (k := k) D q c ε W y *
        M (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i ↦ ginibreHermitianTangentComponent (y i))))) ≤ _
  rw [h]
  apply lintegral_mono
  intro x
  unfold M
  change ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)))*
    ENNReal.ofReal (Real.exp (T*W*Q (toLp 2 (crossoverPositiveDefectZeroExtend E (fun i p ↦ x (i.val,p)))))) ≤
    ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+T*W*Q (toLp 2 x)))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  have hScale := mul_le_mul_of_nonneg_left (crossoverSourcePositiveDefectClippedQuartic_mask_le E ε x)
    (mul_nonneg hT hW.le)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add le_rfl hScale))

end NHBandPoisson
