module

public import NHBandPoisson.CrossoverSpatialCompactPinComparison
public import NHBandPoisson.CrossoverSpatialMicroscopicStrictTail
public import NHBandPoisson.CrossoverSpatialShrinkingCutoffComparison

/-! Removing the microscopic Schur coordinate and anchored-height
restrictions from the exact regular difference. -/

@[expose] public noncomputable section

open Function MeasureTheory Matrix Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

variable {k l W : ℕ}

theorem crossoverSpatialRegularRadialAngularLIntegral_mono
    {f g : (J[l] → M[k]) → (J[l] → U[k]) → ℝ≥0∞} (h : ∀ R Y, f R Y ≤ g R Y) (r q : ℝ) :
    crossoverSpatialRegularRadialAngularLIntegral k l W f r q ≤
      crossoverSpatialRegularRadialAngularLIntegral k l W g r q := by
  unfold crossoverSpatialRegularRadialAngularLIntegral
  exact mul_le_mul' le_rfl (lintegral_mono fun R ↦ mul_le_mul' le_rfl
    (ENNReal.div_le_div_right (lintegral_mono (h _)) _))

theorem crossoverSpatialRegularRadialAngularLIntegral_add
    {f g : (J[l] → M[k]) → (J[l] → U[k]) → ℝ≥0∞}
    (hf : Measurable (uncurry f)) (r q : ℝ) :
    crossoverSpatialRegularRadialAngularLIntegral k l W (fun R Y ↦ f R Y + g R Y) r q =
      crossoverSpatialRegularRadialAngularLIntegral k l W f r q +
        crossoverSpatialRegularRadialAngularLIntegral k l W g r q := by
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := (Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar F[k])).restrict A
  let b (y : J[l] → H[k]) := ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R y i).trace.re))
  let Z := crossoverCompactAngularTangentVolume k l (W-(k+1))
  have hR : Continuous R := continuous_pi fun i ↦
    (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
  have hb : Measurable b := (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply i).comp hR).matrix_trace).const_mul _)).measurable.ennreal_ofReal
  have hFam : Measurable (fun p : (J[l] → H[k]) × (J[l] → U[k]) ↦ f (R p.1) p.2) :=
    hf.comp ((hR.measurable.comp measurable_fst).prodMk measurable_snd)
  have hInt : Measurable (fun y ↦ ∫⁻ Y, f (R y) Y ∂μ) := hFam.lintegral_prod_right'
  have hSplit (y : J[l] → H[k]) :
      (∫⁻ Y, f (R y) Y + g (R y) Y ∂μ) =
        (∫⁻ Y, f (R y) Y ∂μ) + ∫⁻ Y, g (R y) Y ∂μ :=
    lintegral_add_left (hf.comp (measurable_const.prodMk measurable_id)) _
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let D := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) (W-(k+1)))^(l+1)
  change D*(∫⁻ y in S, b y*((∫⁻ Y, f (R y) Y + g (R y) Y ∂μ)/Z)) =
    D*(∫⁻ y in S, b y*((∫⁻ Y, f (R y) Y ∂μ)/Z)) + D*(∫⁻ y in S, b y*((∫⁻ Y, g (R y) Y ∂μ)/Z))
  simp_rw [hSplit,ENNReal.add_div,mul_add]
  have hB : Measurable (fun y ↦ b y*((∫⁻ Y, f (R y) Y ∂μ)/Z)) := hb.mul (hInt.div_const Z)
  rw [lintegral_add_left hB,mul_add]

set_option maxHeartbeats 6400000 in
theorem crossoverSpatialPhysicalPinDifferenceMass_le_sum (x : X[k,l]) (V : N[k,l])
    (ξ : F[k] → ℂ) (T : M[k]) (a : J[l] → ℂ) (r q : ℝ) :
    crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ T a r q ≤
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T a R Y‖) r q +
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T 0 R Y‖) r q := by
  let F (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T a R Y‖
  let G (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ T 0 R Y‖
  have hF : Measurable (uncurry F) := by
    have h := measurable_crossoverSpatialPhysicalPinWeight W (fun _ : X[k,l] ↦ V) measurable_const ξ a
    have hRead : Measurable (fun p : (J[l] → M[k]) × (J[l] → U[k]) ↦ ((x,T),p)) :=
      measurable_const.prodMk measurable_id
    exact (h.comp hRead).norm.ennreal_ofReal
  change _ ≤ crossoverSpatialRegularRadialAngularLIntegral k l W F r q +
    crossoverSpatialRegularRadialAngularLIntegral k l W G r q
  rw [crossoverSpatialPhysicalPinDifferenceMass_eq_regularLIntegral, ← crossoverSpatialRegularRadialAngularLIntegral_add hF]
  apply crossoverSpatialRegularRadialAngularLIntegral_mono
  intro R Y
  unfold F G
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

def crossoverSpatialPhysicalRegularPinDifferenceStrictMass (k l W : ℕ)
    (x : X[k,l]) (V : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
    ∫⁻ u, crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ (schurFlagUpperOfSpectral ξ u) a r q

theorem measurable_crossoverSpatialRegularRadialAngularLIntegral_norm
    (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) :
    Measurable (fun p : X[k,l] × (P[k] → ℂ) ↦
      crossoverSpatialRegularRadialAngularLIntegral k l W
        (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W p.1 (V p.1) ξ
          (schurFlagUpperOfSpectral ξ p.2) a R Y‖) r q) := by
  apply measurable_crossoverSpatialRegularRadialAngularLIntegral
  let Q (p : X[k,l] × (P[k] → ℂ)) := (p.1,schurFlagUpperOfSpectral ξ p.2)
  have hSchur : Continuous (fun u : P[k] → ℂ ↦ schurFlagUpperOfSpectral ξ u) :=
    continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hQ : Measurable Q := measurable_fst.prodMk (hSchur.measurable.comp measurable_snd)
  exact ((measurable_crossoverSpatialPhysicalPinWeight W V hV ξ a).comp
    ((hQ.comp measurable_fst).prodMk measurable_snd)).norm.ennreal_ofReal

set_option maxHeartbeats 6200000 in
theorem measurable_crossoverSpatialPhysicalRegularStrictMass_microscopic (hW : 0 < W)
    (V : X[k,l] → N[k,l]) (hV : Measurable V) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q s : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    Measurable (fun x ↦ crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z a ε r q s) := by
  intro ε z
  let T (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u
  let C (p : X[k,l] × (P[k] → ℂ)) := (W:ℝ)*ginibreRingPhysicalSchurCost p.1 ((ε:ℂ) • T p.2)
  let A := {p : X[k,l] × (P[k] → ℂ) | s ≤ C p}
  let f (p : X[k,l] × (P[k] → ℂ)) := crossoverSpatialRegularRadialAngularLIntegral k l W
    (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W p.1 (V p.1) ξ (T p.2) a R Y‖) r q
  have hT : Continuous T := continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)
  have hP : Measurable (fun p : X[k,l] × (P[k] → ℂ) ↦ (p.1,(ε:ℂ) • T p.2)) :=
    measurable_fst.prodMk ((hT.const_smul (ε:ℂ)).measurable.comp measurable_snd)
  have hC : Measurable C := (measurable_ginibreRingPhysicalSchurCost.comp hP).const_mul _
  have hA : MeasurableSet A := measurableSet_le measurable_const hC
  have hf : Measurable f := measurable_crossoverSpatialRegularRadialAngularLIntegral_norm V hV ξ a r q
  have h (x : X[k,l]) := crossoverSpatialPhysicalRegularStrictMass_eq_microscopic k l W hW x (V x) ξ a r q s
  have hEq (x : X[k,l]) :
      crossoverSpatialPhysicalRegularStrictMass k l W x (V x) z a ε r q s =
        (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] * (∫⁻ u, A.indicator f (x,u)) := by
    rw [h x]
    congr 1
    have hA' := hA.preimage (measurable_const.prodMk (measurable_id (α:=P[k] → ℂ)) : Measurable (fun u ↦ (x,u)))
    change (∫⁻ u in (fun u : P[k] → ℂ ↦ (x,u)) ⁻¹' A, f (x,u)) = _
    rw [← lintegral_indicator hA']
    rfl
  simp_rw [hEq]
  exact measurable_const.mul ((hf.indicator hA).lintegral_prod_right')

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialPhysicalRegularPinDifferenceStrictMass_le_sum (hW : 0 < W)
    (x : X[k,l]) (V : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x V ξ a r q ≤
      crossoverSpatialPhysicalRegularStrictMass k l W x V z a ε r q 0 +
      crossoverSpatialPhysicalRegularStrictMass k l W x V z 0 ε r q 0 := by
  intro ε z
  let f (source : J[l] → ℂ) (u : P[k] → ℂ) :=
    crossoverSpatialRegularRadialAngularLIntegral k l W
      (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ (schurFlagUpperOfSpectral ξ u) source R Y‖) r q
  have hf (source : J[l] → ℂ) : Measurable (f source) := by
    let F₀ (p : X[k,l] × (P[k] → ℂ)) := crossoverSpatialRegularRadialAngularLIntegral k l W
      (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W p.1 V ξ
        (schurFlagUpperOfSpectral ξ p.2) source R Y‖) r q
    have hF₀ : Measurable F₀ := measurable_crossoverSpatialRegularRadialAngularLIntegral_norm
      (k:=k) (l:=l) (W:=W) (fun _ ↦ V) measurable_const ξ source r q
    change Measurable (F₀ ∘ (fun u ↦ (x,u)))
    exact hF₀.comp (measurable_const.prodMk measurable_id)
  let D := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k]
  have hAll : {u : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x
      ((ε:ℂ) • schurFlagUpperOfSpectral ξ u)} = univ :=
    Set.eq_univ_of_forall fun u ↦ mul_nonneg (Nat.cast_nonneg _) (ginibreRingPhysicalSchurCost_nonneg _ _)
  have hMass (source : J[l] → ℂ) :
      crossoverSpatialPhysicalRegularStrictMass k l W x V z source ε r q 0 = D*(∫⁻ u, f source u) := by
    have h := crossoverSpatialPhysicalRegularStrictMass_eq_microscopic k l W hW x V ξ source r q 0
    change _ = D*(∫⁻ u in {u : P[k] → ℂ | 0 ≤ (W:ℝ)*ginibreRingPhysicalSchurCost x
      ((ε:ℂ) • schurFlagUpperOfSpectral ξ u)}, f source u) at h
    rw [hAll,Measure.restrict_univ] at h
    exact h
  rw [hMass a,hMass 0,← mul_add,← lintegral_add_left (hf a)]
  unfold crossoverSpatialPhysicalRegularPinDifferenceStrictMass
  exact mul_le_mul' le_rfl (lintegral_mono fun u ↦
    crossoverSpatialPhysicalPinDifferenceMass_le_sum x V ξ (schurFlagUpperOfSpectral ξ u) a r q)

set_option maxHeartbeats 10000000 in
theorem crossoverSpatialPhysicalRegularPinDifferenceStrictMass_le_compact_add_tail (hW : 0 < W)
    (x : X[k,l]) (V : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) {H b : ℝ}
    (hH : 0 < H) (hb : 0 ≤ b)
    (hFrame : ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let s := (b/(Real.sqrt (k+1:ℝ)*H^2))^2
    crossoverSpatialPhysicalRegularPinDifferenceStrictMass k l W x V ξ a r q ≤
      crossoverSpatialPhysicalCompactPinDifferenceMass k l W b x V ξ a r q +
        (crossoverSpatialPhysicalRegularStrictMass k l W x V z a ε r q s +
          crossoverSpatialPhysicalRegularStrictMass k l W x V z 0 ε r q s) := by
  intro ε z s
  let K := Metric.closedBall (0 : P[k] → ℂ) b
  let D := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k]
  let g (u : P[k] → ℂ) :=
    crossoverSpatialPhysicalPinDifferenceMass k l W x V ξ (schurFlagUpperOfSpectral ξ u) a r q
  let f (source : J[l] → ℂ) (u : P[k] → ℂ) :=
    crossoverSpatialRegularRadialAngularLIntegral k l W
      (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x V ξ (schurFlagUpperOfSpectral ξ u) source R Y‖) r q
  let F₀ (p : X[k,l] × (P[k] → ℂ)) := crossoverSpatialRegularRadialAngularLIntegral k l W
    (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W p.1 V ξ
      (schurFlagUpperOfSpectral ξ p.2) a R Y‖) r q
  have hF₀ : Measurable F₀ := measurable_crossoverSpatialRegularRadialAngularLIntegral_norm
    (k:=k) (l:=l) (W:=W) (fun _ ↦ V) measurable_const ξ a r q
  have hf : Measurable (f a) := by
    change Measurable (F₀ ∘ (fun u ↦ (x,u)))
    exact hF₀.comp (measurable_const.prodMk measurable_id)
  change D*(∫⁻ u, g u) ≤ D*(∫⁻ u in K, g u) + _
  rw [← lintegral_add_compl (s:=K) g Metric.isClosed_closedBall.measurableSet, mul_add]
  refine add_le_add le_rfl ?_
  calc
    D*(∫⁻ u in Kᶜ, g u) ≤ D*(∫⁻ u in Kᶜ, f a u + f 0 u) :=
      mul_le_mul' le_rfl (lintegral_mono fun u ↦ crossoverSpatialPhysicalPinDifferenceMass_le_sum x V ξ (schurFlagUpperOfSpectral ξ u) a r q)
    _ = D*(∫⁻ u in Kᶜ, f a u) + D*(∫⁻ u in Kᶜ, f 0 u) := by
      rw [lintegral_add_left hf, mul_add]
    _ ≤ _ := add_le_add
      (crossoverSpatialPhysicalRegularStrictMass_bounds_microscopic_tail k l W hW x hH hb hFrame V ξ a r q)
      (crossoverSpatialPhysicalRegularStrictMass_bounds_microscopic_tail k l W hW x hH hb hFrame V ξ 0 r q)

end NHBandPoisson
