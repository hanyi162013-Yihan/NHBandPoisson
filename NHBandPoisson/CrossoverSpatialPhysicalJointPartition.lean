module

public import NHBandPoisson.CrossoverPhysicalSpatialFullDefectMass
public import NHBandPoisson.CrossoverPhysicalSpatialRegularMass
public import NHBandPoisson.CrossoverPhysicalSpatialKernelContinuity

/-! The exact conditional radial-angular integral is the sum of the
intact sector and the union of the radial and angular defect sectors. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)

set_option maxHeartbeats 7800000 in
theorem crossoverSpatialPhysicalJointFullMass_eq_regular_add_defect (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (f : (J[l] → M[k]) → (J[l] → U[k]) → ℂ)
    (hf : Measurable (fun p : (J[l] → M[k]) × (J[l] → U[k]) ↦ f p.1 p.2)) (r q : ℝ) :
    crossoverSpatialPhysicalJointFullMass k l W z f =
      crossoverSpatialPhysicalJointRegularMass k l W z f r q +
      crossoverSpatialPhysicalJointDefectMass k l W z f r q := by
  classical
  let w := W-(k+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (x i)
  let S := {x : J[l] → H[k] | ∀ i, ‖R x i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let K := crossoverSpatialRadialProductCone (k+1) (l+1)
  let Z := crossoverCompactAngularTangentVolume k l w
  let D := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let b (x : J[l] → H[k]) := ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re))
  let h (x : J[l] → H[k]) (Y : J[l] → U[k]) := ENNReal.ofReal
    (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖*‖f (R x) Y‖)
  let α (x : J[l] → H[k]) := ∫⁻ Y in A, h x Y ∂μ
  let δ (x : J[l] → H[k]) := ∫⁻ Y,
    if (crossoverWishartRadiusDefectSites r (R x)).Nonempty ∨
      (crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)).Nonempty
    then h x Y else 0 ∂μ
  have hRc : Continuous R := continuous_pi fun i ↦
    (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
  have hb : Measurable b := (Real.continuous_exp.comp
    ((continuous_finsetSum _ fun i _ ↦ (Complex.continuous_re.comp
      ((continuous_apply i).comp hRc).matrix_trace)).const_mul _)).measurable.ennreal_ofReal
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {x | ‖R x i-1‖ ≤ r} by ext x; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((((continuous_apply i).comp hRc).sub continuous_const).norm.measurable) measurable_const
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
      by ext Y; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  have hα : Measurable α := by
    have hOrd (i : J[l]) : Continuous (fun p : (J[l] → H[k]) × (J[l] → U[k]) ↦
        ginibreRingOrdinaryRedistributedFactor (z i) (R p.1) p.2 i) :=
      (continuous_ginibreRingOrdinaryRedistributedFactor (z i) i).comp
        ((hRc.comp continuous_fst).prodMk continuous_snd)
    have hh : Measurable (fun p : (J[l] → H[k]) × (J[l] → U[k]) ↦ h p.1 p.2) :=
      ((continuous_finsetProd _ (fun i _ ↦ (hOrd i).pow w)).measurable.norm.mul
        ((hf.comp ((hRc.measurable.comp measurable_fst).prodMk measurable_snd)).norm)).ennreal_ofReal
    exact hh.lintegral_prod_right' (ν:=μ.restrict A)
  have hRad (x : J[l] → H[k]) :
      (crossoverWishartRadiusDefectSites r (R x)).Nonempty ↔ x ∉ S := by
    simp [Finset.Nonempty,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect,S,not_forall,not_le]
  have hAng (Y : J[l] → U[k]) :
      (crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)).Nonempty ↔ Y ∉ A := by
    simp [Finset.Nonempty,crossoverCompactAngularDefectSet,A,not_forall,not_lt]
  have hDecomp (x : J[l] → H[k]) : (∫⁻ Y, h x Y ∂μ) = S.indicator α x+δ x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      unfold δ
      simp_rw [hRad,hAng,not_not_intro hx,false_or]
      have hInd : (fun Y ↦ if Y ∉ A then h x Y else 0) = Aᶜ.indicator (h x) := by
        funext Y
        by_cases hy : Y ∈ A <;> simp [hy]
      rw [hInd,lintegral_indicator hA.compl]
      exact (lintegral_add_compl (h x) hA).symm
    · rw [indicator_of_notMem hx,zero_add]
      unfold δ
      have hBad := (hRad x).mpr hx
      simp only [hBad,true_or,ite_true]
  have hSplit (x : J[l] → H[k]) : b x*((∫⁻ Y, h x Y ∂μ)/Z) =
      S.indicator (fun y ↦ b y*(α y/Z)) x + b x*(δ x/Z) := by
    rw [hDecomp,ENNReal.add_div,mul_add]
    by_cases hx : x ∈ S <;> simp [hx]
  change D*(∫⁻ x in K, b x*((∫⁻ Y, h x Y ∂μ)/Z)) =
    D*(∫⁻ x in K∩S, b x*(α x/Z)) + D*(∫⁻ x in K, b x*(δ x/Z))
  simp_rw [hSplit]
  have hαb : Measurable (fun y ↦ b y*(α y/Z)) := hb.mul (hα.div_const Z)
  rw [lintegral_add_left (hαb.indicator hS),
    lintegral_indicator hS, Measure.restrict_restrict hS,inter_comm S K, mul_add]

end NHBandPoisson
