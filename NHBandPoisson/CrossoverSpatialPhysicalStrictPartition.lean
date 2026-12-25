module

public import NHBandPoisson.CrossoverSpatialPhysicalJointPartition
public import NHBandPoisson.CrossoverPhysicalSpatialFullStrictMass
public import NHBandPoisson.CrossoverPhysicalSpatialRegularStrictMass

/-! The regular and defective masses partition the full physical
strict Schur integral with its exact Gaussian pin factor. -/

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

set_option maxHeartbeats 6500000 in
theorem measurable_crossoverSpatialPhysicalJointRegularMass_family {k l W : ℕ}
    {T : Type*} [MeasurableSpace T]
    (z : J[l] → F[k] → ℂ)
    (f : T → (J[l] → M[k]) → (J[l] → U[k]) → ℂ)
    (hf : Measurable (fun p : T × ((J[l] → M[k]) × (J[l] → U[k])) ↦ f p.1 p.2.1 p.2.2))
    (r q : ℝ) :
    Measurable (fun t ↦ crossoverSpatialPhysicalJointRegularMass k l W z (f t) r q) := by
  let R (x : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (x i)
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {x | ∀ i, ‖R x i-1‖ ≤ r}
  let μ := (Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))).restrict A
  let ν := (volume : Measure (J[l] → H[k])).restrict S
  let w := W-(k+1)
  let Z := crossoverCompactAngularTangentVolume k l w
  let F₀ (p : (T × (J[l] → H[k])) × (J[l] → U[k])) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R p.1.2) p.2 i ^ w‖ *
      ‖f p.1.1 (R p.1.2) p.2‖)
  let b (p : T × (J[l] → H[k])) := ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R p.2 i).trace.re))
  have hR : Continuous R := continuous_pi fun i ↦
    (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
  let read (p : (T × (J[l] → H[k])) × (J[l] → U[k])) : (J[l] → M[k]) × (J[l] → U[k]) :=
    (R p.1.2,p.2)
  have hRead : Measurable read :=
    (hR.measurable.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hOrd (i : J[l]) : Measurable (fun p : (T × (J[l] → H[k])) × (J[l] → U[k]) ↦
      ginibreRingOrdinaryRedistributedFactor (z i) (R p.1.2) p.2 i) := by
    let F (p : (J[l] → M[k]) × (J[l] → U[k])) := ginibreRingOrdinaryRedistributedFactor (z i) p.1 p.2 i
    have hF : Measurable F := (continuous_ginibreRingOrdinaryRedistributedFactor (z i) i).measurable
    change Measurable (F ∘ read)
    exact hF.comp hRead
  have hf' : Measurable (fun p : (T × (J[l] → H[k])) × (J[l] → U[k]) ↦ f p.1.1 (R p.1.2) p.2) := by
    let F (p : T × ((J[l] → M[k]) × (J[l] → U[k]))) := f p.1 p.2.1 p.2.2
    let L (p : (T × (J[l] → H[k])) × (J[l] → U[k])) := (p.1.1,read p)
    have hL : Measurable L := (measurable_fst.comp measurable_fst).prodMk hRead
    change Measurable (F ∘ L)
    exact hf.comp hL
  have hProd : Measurable (fun p : (T × (J[l] → H[k])) × (J[l] → U[k]) ↦
      ∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R p.1.2) p.2 i ^ w) :=
    Finset.measurable_fun_prod _ (fun i _ ↦ (hOrd i).pow_const w)
  have hF₀ : Measurable F₀ := (hProd.norm.mul hf'.norm).ennreal_ofReal
  have hb : Measurable b := ((Real.continuous_exp.comp
    ((continuous_finsetSum _ fun i _ ↦ Complex.continuous_re.comp ((continuous_apply i).comp hR).matrix_trace)
      |>.const_mul (-(W:ℝ)))).measurable.ennreal_ofReal).comp measurable_snd
  have hIn : Measurable (fun p : T × (J[l] → H[k]) ↦ ∫⁻ Y, F₀ (p,Y) ∂μ) :=
    hF₀.lintegral_prod_right' (ν:=μ)
  have hOut : Measurable (fun p : T × (J[l] → H[k]) ↦ b p*((∫⁻ Y, F₀ (p,Y) ∂μ)/Z)) :=
    hb.mul (hIn.div_const Z)
  have hInt := hOut.lintegral_prod_right' (ν:=ν)
  change Measurable (fun t ↦ (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x, b (t,x)*((∫⁻ Y, F₀ ((t,x),Y) ∂μ)/Z) ∂ν)
  exact measurable_const.mul hInt

set_option maxHeartbeats 9500000 in
theorem crossoverSpatialPhysicalFullStrictMass_eq_regular_add_defect (k l W : ℕ)
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε r q : ℝ) :
    crossoverSpatialPhysicalFullStrictMass k l W x U z a ε =
      crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r q 0 +
      crossoverSpatialPhysicalDefectStrictMass k l W x U z a ε r q 0 := by
  let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
  let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card (F[k] × F[k])
  let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
  let T (t : P[k] → ℂ) := schurFlagUpperOfSpectral z t
  let B (t : P[k] → ℂ) (i : J[l]) := T t-((ε:ℂ)*a i) • (1:M[k])
  let d (t : P[k] → ℂ) R Y := ginibreRingSpatialSpecialRadialFactor z (B t) a ε V U R Y / Δ
  let J₀ := (ENNReal.ofReal (((l+1:ℝ)*W)/Real.pi))^Fintype.card P[k]
  let g (t : P[k] → ℂ) := ENNReal.ofReal (Real.exp (-((W:ℝ)*ginibreSpatialMeanCost
    ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (B t))))
  have hT : Continuous T := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B := continuous_pi fun i ↦ hT.sub continuous_const
  let read (p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
    (B p.1,p.2)
  have hRead : Continuous read := (hB.comp continuous_fst).prodMk continuous_snd
  let f (p : (J[l] → M[k]) × ((J[l] → M[k]) × (J[l] → U[k]))) :=
    ginibreRingSpatialSpecialRadialFactor z p.1 a ε V U p.2.1 p.2.2
  have hf : Continuous f := continuous_ginibreRingSpatialSpecialRadialFactor z a ε V U
  have hd : Measurable (fun p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k])) ↦ d p.1 p.2.1 p.2.2) := by
    change Measurable (fun p ↦ (f ∘ read) p/Δ)
    exact ((hf.comp hRead).div_const Δ).measurable
  let C (T : J[l] → M[k]) := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V T
  have hC : Continuous C := continuous_ginibreSpatialMeanCost_fixedFrame V
  have hg : Measurable g := by
    change Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-((W:ℝ)*(C ∘ B) t))))
    exact (Real.continuous_exp.comp ((hC.comp hB).const_mul (W:ℝ)).neg).measurable.ennreal_ofReal
  have hInt (t : P[k] → ℂ) :
      crossoverSpatialPhysicalJointFullMass k l W z' (d t) =
        crossoverSpatialPhysicalJointRegularMass k l W z' (d t) r q +
        crossoverSpatialPhysicalJointDefectMass k l W z' (d t) r q := by
    apply crossoverSpatialPhysicalJointFullMass_eq_regular_add_defect
    let put (p : (J[l] → M[k]) × (J[l] → U[k])) := (t,p)
    have hPut : Measurable put := measurable_const.prodMk measurable_id
    change Measurable ((fun p : (P[k] → ℂ) × ((J[l] → M[k]) × (J[l] → U[k])) ↦ d p.1 p.2.1 p.2.2) ∘ put)
    exact hd.comp hPut
  have hAll : {t : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)} = univ :=
    Set.eq_univ_of_forall fun t ↦ mul_nonneg (Nat.cast_nonneg _) (ginibreRingPhysicalSchurCost_nonneg _ _)
  change J₀*(∫⁻ t, g t*crossoverSpatialPhysicalJointFullMass k l W z' (d t)) =
    J₀*(∫⁻ t in {t : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)},
      g t*crossoverSpatialPhysicalJointRegularMass k l W z' (d t) r q) +
    J₀*(∫⁻ t in {t : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x (T t)},
      g t*crossoverSpatialPhysicalJointDefectMass k l W z' (d t) r q)
  rw [hAll,Measure.restrict_univ]
  simp_rw [hInt,mul_add]
  have hm : Measurable (fun t ↦ g t*crossoverSpatialPhysicalJointRegularMass k l W z' (d t) r q) :=
    hg.mul (measurable_crossoverSpatialPhysicalJointRegularMass_family z' d hd r q)
  rw [lintegral_add_left hm,mul_add]

end NHBandPoisson
