module

public import NHBandPoisson.CrossoverSpatialMicroscopicStrictMass

/-! The radial and angular reference is a measure on the exact physical
coordinates. Its regular restriction is the one used by the source comparison. -/

@[expose] public noncomputable section

open Function MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "C[" k "," l "]" => (J[l] → H[k]) × (J[l] → U[k])

def crossoverSpatialRadialRead (k l : ℕ) (y : J[l] → H[k]) : J[l] → M[k] :=
  fun i ↦ hermitianMatrixOfCoordinates (y i)

theorem continuous_crossoverSpatialRadialRead (k l : ℕ) :
    Continuous (crossoverSpatialRadialRead k l) :=
  continuous_pi fun i ↦ (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)

def crossoverSpatialRadialGaussianWeight (k l W : ℕ) (y : J[l] → H[k]) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (crossoverSpatialRadialRead k l y i).trace.re))

theorem measurable_crossoverSpatialRadialGaussianWeight (k l W : ℕ) :
    Measurable (crossoverSpatialRadialGaussianWeight k l W) :=
  (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ ↦ Complex.continuous_re.comp
    ((continuous_apply i).comp (continuous_crossoverSpatialRadialRead k l)).matrix_trace).const_mul _)).measurable.ennreal_ofReal

def crossoverSpatialFullRadialAngularMeasure (k l W : ℕ) : Measure C[k,l] :=
  let w := W-(k+1)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let c := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let Z := crossoverCompactAngularTangentVolume k l w
  c • (((volume : Measure (J[l] → H[k])).restrict S).withDensity
    (crossoverSpatialRadialGaussianWeight k l W)).prod (Z⁻¹ • μ)

instance crossoverSpatialFullRadialAngularMeasure_sFinite (k l W : ℕ) :
    SFinite (crossoverSpatialFullRadialAngularMeasure k l W) := by
  let w := W-(k+1)
  let ν := (volume : Measure (J[l] → H[k])).restrict (crossoverSpatialRadialProductCone (k+1) (l+1))
  let η := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let c := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let Z := crossoverCompactAngularTangentVolume k l w
  let a := ν.withDensity (crossoverSpatialRadialGaussianWeight k l W)
  let b := Z⁻¹ • η
  have : SFinite ν := by dsimp only [ν]; infer_instance
  have : SFinite η := by dsimp only [η]; infer_instance
  have : SFinite a := by dsimp only [a]; infer_instance
  have : SFinite b := by dsimp only [b]; infer_instance
  have : SFinite (a.prod b) := Measure.prod.instSFinite
  change SFinite (c • (a.prod b))
  infer_instance

def crossoverSpatialRegularRadialAngularDomain (k l : ℕ) (r q : ℝ) : Set C[k,l] :=
  {y : J[l] → H[k] | ∀ i, ‖crossoverSpatialRadialRead k l y i-1‖ ≤ r} ×ˢ
    {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}

theorem measurableSet_crossoverSpatialRegularRadialAngularDomain (k l : ℕ) (r q : ℝ) :
    MeasurableSet (crossoverSpatialRegularRadialAngularDomain k l r q) := by
  let R := crossoverSpatialRadialRead k l
  have hR := continuous_crossoverSpatialRadialRead k l
  have hS : MeasurableSet {y : J[l] → H[k] | ∀ i, ‖R y i-1‖ ≤ r} := by
    rw [show {y | ∀ i, ‖R y i-1‖ ≤ r} = ⋂ i, {y | ‖R y i-1‖ ≤ r} by ext y; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((((continuous_apply i).comp hR).sub continuous_const).norm.measurable) measurable_const
  have hA : MeasurableSet {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q} := by
    rw [show {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q} =
      ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q} by ext Y; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  exact hS.prod hA

theorem mem_compl_crossoverSpatialRegularRadialAngularDomain_iff (k l : ℕ) (r q : ℝ) (p : C[k,l]) :
    p ∈ (crossoverSpatialRegularRadialAngularDomain k l r q)ᶜ ↔
      (crossoverWishartRadiusDefectSites r (crossoverSpatialRadialRead k l p.1)).Nonempty ∨
      (crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement p.2)).Nonempty := by
  simp only [crossoverSpatialRegularRadialAngularDomain, Set.mem_compl_iff, Set.mem_prod, Set.mem_ofPred_eq,
    not_and_or]
  simp [Finset.Nonempty,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect,
    crossoverCompactAngularDefectSet,not_forall,not_le,not_lt]

theorem lintegral_crossoverSpatialFullRadialAngularMeasure (k l W : ℕ)
    (f : C[k,l] → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂crossoverSpatialFullRadialAngularMeasure k l W) =
      (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) (W-(k+1)))^(l+1) *
        ∫⁻ y in crossoverSpatialRadialProductCone (k+1) (l+1), crossoverSpatialRadialGaussianWeight k l W y *
          ((∫⁻ Y, f (y,Y) ∂Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])) /
            crossoverCompactAngularTangentVolume k l (W-(k+1))) := by
  let w := W-(k+1)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let c := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let Z := crossoverCompactAngularTangentVolume k l w
  let ν := (volume : Measure (J[l] → H[k])).restrict S
  let g := crossoverSpatialRadialGaussianWeight k l W
  have hg := measurable_crossoverSpatialRadialGaussianWeight k l W
  change (∫⁻ p, f p ∂ c • (ν.withDensity g).prod (Z⁻¹ • μ)) = _
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable
      (hf.lintegral_prod_right' (ν:=Z⁻¹ • μ)).aemeasurable]
  simp_rw [lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm Z⁻¹, Pi.mul_apply]
  rfl

theorem lintegral_crossoverSpatialRegularRadialAngularDomain (k l W : ℕ) (r q : ℝ)
    (f : (J[l] → M[k]) → (J[l] → U[k]) → ℝ≥0∞) (hf : Measurable (uncurry f)) :
    (∫⁻ p in crossoverSpatialRegularRadialAngularDomain k l r q,
      f (crossoverSpatialRadialRead k l p.1) p.2 ∂crossoverSpatialFullRadialAngularMeasure k l W) =
      crossoverSpatialRegularRadialAngularLIntegral k l W f r q := by
  let R := crossoverSpatialRadialRead k l
  let S := {y : J[l] → H[k] | ∀ i, ‖R y i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let K := crossoverSpatialRadialProductCone (k+1) (l+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])
  let Z := crossoverCompactAngularTangentVolume k l (W-(k+1))
  let D := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) (W-(k+1)))^(l+1)
  let b := crossoverSpatialRadialGaussianWeight k l W
  let F (p : C[k,l]) := f (R p.1) p.2
  have hF : Measurable F := hf.comp (((continuous_crossoverSpatialRadialRead k l).measurable.comp
    measurable_fst).prodMk measurable_snd)
  have hT := measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {y | ‖R y i-1‖ ≤ r} by ext y; simp [S]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      ((((continuous_apply i).comp (continuous_crossoverSpatialRadialRead k l)).sub continuous_const).norm.measurable)
      measurable_const
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
      by ext Y; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  rw [← lintegral_indicator hT, lintegral_crossoverSpatialFullRadialAngularMeasure _ _ _ _ (hF.indicator hT)]
  have hInt (y : J[l] → H[k]) :
      (∫⁻ Y, (S ×ˢ A).indicator F (y,Y) ∂μ) = S.indicator (fun x ↦ ∫⁻ Y in A, f (R x) Y ∂μ) y := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, ← lintegral_indicator hA]
      apply lintegral_congr
      intro Y
      by_cases hY : Y ∈ A <;> simp [hy,hY,F]
    · rw [indicator_of_notMem hy]
      have he (Y : J[l] → U[k]) : (S ×ˢ A).indicator F (y,Y) = 0 := indicator_of_notMem (fun h ↦ hy h.1) _
      simp_rw [he, lintegral_zero]
  have he (y : J[l] → H[k]) :
      b y*((∫⁻ Y, (S ×ˢ A).indicator F (y,Y) ∂μ)/Z) =
        S.indicator (fun x ↦ b x*((∫⁻ Y in A, f (R x) Y ∂μ)/Z)) y := by
    rw [hInt]
    by_cases hy : y ∈ S <;> simp [hy]
  change D*(∫⁻ y in K, b y*((∫⁻ Y, (S ×ˢ A).indicator F (y,Y) ∂μ)/Z)) =
    D*(∫⁻ y in K∩S, b y*((∫⁻ Y in A, f (R y) Y ∂μ)/Z))
  simp_rw [he]
  rw [lintegral_indicator hS, Measure.restrict_restrict hS, inter_comm S K]

end NHBandPoisson
