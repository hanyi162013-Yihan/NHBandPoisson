module

public import NHBandPoisson.CrossoverSpatialPhysicalStrictPartition
public import NHBandPoisson.CrossoverSpatialRegularStrictCutoffs
public import NHBandPoisson.CrossoverSpatialPhysicalPinDifferenceMass

/-! The exact regular absolute mass in microscopic strict Schur coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

/-- Radial and angular integration in the exact regular comparison units. -/
def crossoverSpatialRegularRadialAngularLIntegral (k l W : ℕ)
    (f : (J[l] → M[k]) → (J[l] → U[k]) → ℝ≥0∞) (r q : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re)) *
      ((∫⁻ Y in A, f (R y) Y ∂μ) / crossoverCompactAngularTangentVolume k l w)

theorem crossoverSpatialPhysicalPinDifferenceMass_eq_regularLIntegral (k l W : ℕ)
    (x : X[k,l]) (V : N[k,l]) (ξ : F[k] → ℂ) (B : M[k]) (a : J[l] → ℂ) (r q : ℝ) :
    crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ B a r q =
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ B a R Y -
          crossoverSpatialPhysicalPinWeight W x V ξ B 0 R Y‖) r q := rfl

theorem crossoverSpatialRegularRadialAngularLIntegral_const_mul (k l W : ℕ)
    (f : (J[l] → M[k]) → (J[l] → U[k]) → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) (r q : ℝ) :
    crossoverSpatialRegularRadialAngularLIntegral k l W (fun R Y ↦ c*f R Y) r q =
      c*crossoverSpatialRegularRadialAngularLIntegral k l W f r q := by
  unfold crossoverSpatialRegularRadialAngularLIntegral
  simp_rw [lintegral_const_mul' _ _ hc, div_eq_mul_inv, mul_assoc, mul_left_comm _ c]
  rw [lintegral_const_mul' _ _ hc]
  ac_rfl

set_option maxHeartbeats 5500000 in
theorem crossoverSpatialRegularRadialAngularLIntegral_norm_weightedPin (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (B : M[k]) (a : J[l] → ℂ) (r q : ℝ) (g₀ : (J[l]→U[k])→ℂ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let T (i : J[l]) := (ε:ℂ) • (B-a i • (1:M[k]))
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
    ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T)) *
      crossoverSpatialPhysicalJointRegularMass k l W (fun i j ↦ z j-(ε:ℂ)*a i)
        (fun R Y ↦ g₀ Y*(ginibreRingSpatialSpecialRadialFactor z T a ε V U R Y/Δ)) r q =
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖g₀ Y*crossoverSpatialPhysicalPinWeight W x U ξ B a R Y‖) r q := by
  intro ε z V T Δ
  let e := Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T)
  let w := W-(k+1)
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let g (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) R Y i ^ w‖ *
      ‖g₀ Y*(ginibreRingSpatialSpecialRadialFactor z T a ε V U R Y/Δ)‖)
  change ENNReal.ofReal e * crossoverSpatialRegularRadialAngularLIntegral k l W g r q = _
  rw [← crossoverSpatialRegularRadialAngularLIntegral_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext R Y
  have hz (i : J[l]) : z' i = fun j ↦ (ε:ℂ)*(ξ j-a i) := by
    funext j
    exact (mul_sub _ _ _).symm
  change ENNReal.ofReal e * g R Y = ENNReal.ofReal
    ‖g₀ Y*(((∏ i, ginibreRingOrdinaryRedistributedFactor (fun j ↦ (ε:ℂ)*(ξ j-a i)) R Y i ^ w)*(e:ℂ)) *
      (ginibreRingSpatialSpecialRadialFactor z T a ε V U R Y/Δ))‖
  have he : 0 ≤ e := Real.exp_nonneg _
  unfold g
  rw [← ENNReal.ofReal_mul he]
  congr 1
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg he, ← hz]
  ac_rfl

set_option maxHeartbeats 5500000 in
theorem crossoverSpatialRegularRadialAngularLIntegral_norm_pinWeight (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (B : M[k]) (a : J[l] → ℂ) (r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let T (i : J[l]) := (ε:ℂ) • (B-a i • (1:M[k]))
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
    ENNReal.ofReal (Real.exp (-(W:ℝ)*ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T)) *
      crossoverSpatialPhysicalJointRegularMass k l W (fun i j ↦ z j-(ε:ℂ)*a i)
        (fun R Y ↦ ginibreRingSpatialSpecialRadialFactor z T a ε V U R Y/Δ) r q =
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ B a R Y‖) r q :=
  by
    simpa only [one_mul] using crossoverSpatialRegularRadialAngularLIntegral_norm_weightedPin
      k l W x U ξ B a r q (fun _ ↦ 1)

set_option maxHeartbeats 9000000 in
theorem crossoverSpatialPhysicalRegularStrictMass_weighted_eq_microscopic (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q s : ℝ)
    (g₀ : (J[l]→U[k])→ℂ) (hg₀ : Measurable g₀) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let T (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u
    let A := schurFlagUpperOfSpectral z
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let B (t : P[k]→ℂ) (i : J[l]) := A t-((ε:ℂ)*a i) • (1:M[k])
    let d (t : P[k]→ℂ) R Y := g₀ Y*(ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y / Δ)
    let E := {t : P[k]→ℂ | s ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (A t)}
    let g (t : P[k]→ℂ) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost
      ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t))))
    (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] *
      (∫⁻ t in E, g t*crossoverSpatialPhysicalJointRegularMass k l W z' (d t) r q) =
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
        ∫⁻ u in {u : P[k] → ℂ | s ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x ((ε:ℂ) • T u)},
          crossoverSpatialRegularRadialAngularLIntegral k l W
            (fun R Y ↦ ENNReal.ofReal ‖g₀ Y*crossoverSpatialPhysicalPinWeight W x U ξ (T u) a R Y‖) r q := by
  intro ε z T A V Δ z' B d E g
  let f (t : P[k] → ℂ) := g t * crossoverSpatialPhysicalJointRegularMass k l W z' (d t) r q
  have hA : Continuous A := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B := continuous_pi fun i ↦ hA.sub continuous_const
  let adapt (p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k]))) := (B p.1,p.2)
  have hAdapt : Continuous adapt := (hB.comp continuous_fst).prodMk continuous_snd
  have hd : Measurable (fun p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k])) ↦ d p.1 p.2.1 p.2.2) := by
    let F (p : (J[l] → M[k]) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
      ginibreRingSpatialSpecialRadialFactor z p.1 a ε V U p.2.1 p.2.2
    have hF : Continuous F := continuous_ginibreRingSpatialSpecialRadialFactor z a ε V U
    change Measurable (fun p ↦ g₀ p.2.2*((F ∘ adapt) p/Δ))
    exact (hg₀.comp measurable_snd.snd).mul ((hF.comp hAdapt).div_const Δ).measurable
  let C (T : J[l] → M[k]) := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T
  have hC : Continuous C := continuous_ginibreSpatialMeanCost_fixedFrame V
  have hg : Measurable g := by
    change Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-((W:ℝ)*(C ∘ B) t))))
    exact (Real.continuous_exp.comp ((hC.comp hB).const_mul (W:ℝ)).neg).measurable.ennreal_ofReal
  have hf : Measurable f := hg.mul (measurable_crossoverSpatialPhysicalJointRegularMass_family z' d hd r q)
  have hCost : Continuous (ginibreRingPhysicalSchurCost x) := by
    unfold ginibreRingPhysicalSchurCost ginibreSchurFrameCost ginibreSchurFramePairing
    fun_prop
  have hE : MeasurableSet E := measurableSet_le measurable_const
    ((hCost.comp hA).const_mul (W:ℝ)).measurable
  have hN : 0 < (l+1:ℝ)*W := mul_pos (by positivity) (Nat.cast_pos.mpr hW)
  change (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k] * (∫⁻ t in E, f t) = _
  rw [← lintegral_complexCoordinateScale_restrict_eq _ hN f hf E hE]
  congr 1
  · have hScale u : A ((ε:ℂ) • u) = (ε:ℂ) • T u := schurFlagUpperOfSpectral_scale (ε:ℂ) ξ u
    have hDom : (fun u : P[k] → ℂ ↦ (ε:ℂ) • u) ⁻¹' E =
        {u : P[k] → ℂ | s ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x ((ε:ℂ) • T u)} := by
      ext u
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hScale]
    change (∫⁻ u in (fun u : P[k] → ℂ ↦ (ε:ℂ) • u) ⁻¹' E, f ((ε:ℂ) • u)) = _
    rw [hDom]
    apply lintegral_congr
    intro u
    have hB' : B ((ε:ℂ) • u) = fun i ↦ (ε:ℂ) • (T u-a i • (1:M[k])) := by
      funext i
      simp only [B,hScale,smul_sub,smul_smul]
    have h := crossoverSpatialRegularRadialAngularLIntegral_norm_weightedPin k l W x U ξ (T u) a r q g₀
    simpa only [f,g,d,hB',neg_mul,z',z,V,Δ,ε] using h

set_option maxHeartbeats 9000000 in
theorem crossoverSpatialPhysicalRegularStrictMass_eq_microscopic (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q s : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let T (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u
    crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r q s =
      (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
        ∫⁻ u in {u : P[k] → ℂ | s ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x ((ε:ℂ) • T u)},
          crossoverSpatialRegularRadialAngularLIntegral k l W
            (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ (T u) a R Y‖) r q := by
  intro ε z T
  simpa only [one_mul,crossoverSpatialPhysicalRegularStrictMass,ε,z,T] using
    crossoverSpatialPhysicalRegularStrictMass_weighted_eq_microscopic k l W hW x U ξ a r q s
      (fun _ ↦ 1) measurable_const

end NHBandPoisson
