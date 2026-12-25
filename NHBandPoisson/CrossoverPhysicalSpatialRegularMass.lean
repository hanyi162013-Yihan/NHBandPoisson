module

public import NHBandPoisson.CrossoverPhysicalSpatialEnergyDefectBound
public import NHBandPoisson.CrossoverPhysicalSpatialDefectStrictMass
public import NHBandPoisson.CrossoverSpatialOrdinaryRegularMass

/-! The centered physical special determinant on the intact radial
and angular chart separates into the positive frame envelope and the
uniform regular ordinary mass. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "I[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

def crossoverSpatialPhysicalJointRegularMass (k l W : ℕ)
    (z : J[l] → F[k] → ℂ) (f : (J[l] → M[k]) → (J[l] → U[k]) → ℂ) (r q : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (x i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {x | ∀ i, ‖R x i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let Z := crossoverCompactAngularTangentVolume k l w
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) *
      ((∫⁻ Y in A, ENNReal.ofReal
        (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖ * ‖f (R x) Y‖) ∂μ)/Z)

theorem crossoverSpatialPhysicalJointRegularMass_le_of_norm_le {k l W : ℕ}
    (z : J[l] → F[k] → ℂ) (r q : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {f g : (J[l] → M[k]) → (J[l] → U[k]) → ℂ}
    (h : ∀ R Y, ‖f R Y‖ ≤ c * ‖g R Y‖) :
    crossoverSpatialPhysicalJointRegularMass k l W z f r q ≤
      ENNReal.ofReal c * crossoverSpatialPhysicalJointRegularMass k l W z g r q := by
  unfold crossoverSpatialPhysicalJointRegularMass
  dsimp only
  simp only [div_eq_mul_inv]
  rw [mul_left_comm (ENNReal.ofReal c), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (lintegral_mono fun x ↦ ?_)
  rw [mul_left_comm (ENNReal.ofReal c), ← mul_assoc (ENNReal.ofReal c),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl (mul_le_mul' (lintegral_mono fun Y ↦ ?_) le_rfl)
  rw [← ENNReal.ofReal_mul hc, mul_left_comm c]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _))

set_option maxHeartbeats 7600000 in
theorem exists_crossoverSpatialPhysicalJointRegularMass_le_with_angularReserve
    (k : ℕ) {β τ θ η : ℝ} (_hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (B D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d →
    q ≤ ρ^2 → (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let det (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
      ginibreRingSpatialSpecialRadialFactor z (fun i => (ε:ℂ) • (B-a i • 1)) a ε V U R Y/Δ
    crossoverSpatialPhysicalJointRegularMass k l W z'
      (fun R Y ↦ (Real.exp (η*∑ i, ginibreRingAngularGap Y i):ℂ) * det R Y) r q ≤
      ENNReal.ofReal (crossoverSpatialDefectFrameFactor x B D a ε τ θ K C) *
        crossoverSpatialOrdinaryRegularWeightedMass k l W z' r q (C+η)
          (crossoverShiftedWishartRadialEnergyWeight r A C) := by
  obtain ⟨b,hb,d,K,_,C,A,hd,hK,_,hC,hA,Hspec⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_energy_with_defects_at_zero k hβ hτ hθ
  refine ⟨b,hb,d,K,C,A,hd,hK,hC,hA,?_⟩
  intro l W hL hbL x hx z B D a ε r ρ q hz hr hrd hρ hρd hq hxSize U hU V hV Δ z' det
  let w := W-(k+1)
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let R (u : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (u i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {u | ∀ i, ‖R u i-1‖ ≤ r}
  let T := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let Z := crossoverCompactAngularTangentVolume k l w
  let F := crossoverSpatialDefectFrameFactor x B D a ε τ θ K C
  let g := crossoverShiftedWishartRadialEnergyWeight (k:=k+1) (l:=l) r A C
  let det' (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
    (Real.exp (η*∑ i, ginibreRingAngularGap Y i):ℂ) * det R Y
  let m (u : J[l] → H[k]) (Y : J[l] → U[k]) :=
    ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖) *
      ENNReal.ofReal (Real.exp ((C+η)*∑ i, ginibreRingAngularGap Y i))
  have hS : MeasurableSet S := by
    apply (measurableSet_crossoverSpatialRadialProductCone _ _).inter
    rw [show {u : J[l] → H[k] | ∀ i, ‖R u i-1‖ ≤ r} =
      ⋂ i, {u | ‖R u i-1‖ ≤ r} by ext u; simp]
    apply MeasurableSet.iInter
    intro i
    have hR : Continuous (fun u : J[l] → H[k] ↦ R u i) :=
      (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
    exact measurableSet_le ((hR.sub continuous_const).norm.measurable) measurable_const
  have hT : MeasurableSet T := by
    rw [show T = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q}
      by ext Y; simp [T]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  have hPoint (u : J[l] → H[k]) (hu : u ∈ S) (Y : J[l] → U[k]) (hY : Y ∈ T) :
      ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖*‖det' (R u) Y‖) ≤
      (ENNReal.ofReal F*g (R u))*m u Y := by
    have hEmptyRad : crossoverWishartRadiusDefectSites r (R u) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hBad : r < ‖R u i-1‖ := by simpa [crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect] using hi
      exact (not_lt_of_ge (hu.2 i)) hBad
    have hSmall : crossoverCompactAngularDefectSet (ρ^2) (ginibreRingAngularIncrement Y) ⊆ ∅ := by
      intro i hi
      have hBad : ρ^2 ≤ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
        simpa [crossoverCompactAngularDefectSet] using hi
      exact (not_lt_of_ge (hq.trans hBad) (hY i)).elim
    have hEmptyAng : crossoverAngularRadiusDefectSites ρ Y = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have h := crossoverAngularRadiusDefectSites_subset_crossoverCompactDamagedPairSet Y hρ hSmall hi
        simp [mem_crossoverCompactDamagedPairSet] at h
    have h := Hspec hL hbL x hx z (R u) Y B D a ε r ρ hz hr hrd hρ hρd
      (fun i ↦ isHermitian_hermitianMatrixOfCoordinates (u i)) hxSize U hU hV
    dsimp only at h
    rw [hEmptyRad,hEmptyAng,Finset.prod_empty,Finset.card_empty,pow_zero,mul_one,mul_one] at h
    let G := Real.exp (A*|ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r (R u))|+
      C*ginibreWishartFieldClippedOperatorEnergy (R u))
    let Q := Real.exp ((C+η)*∑ i, ginibreRingAngularGap Y i)
    have hSpec : ‖det' (R u) Y‖ ≤ F*G*Q := by
      dsimp only [det']
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
      unfold F G Q crossoverSpatialDefectFrameFactor
      dsimp only
      rw [mul_left_comm (Real.exp (η*∑ i,ginibreRingAngularGap Y i))]
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    let V₀ := ‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖
    have hOrd : 0 ≤ V₀ := norm_nonneg _
    have hF : 0 ≤ F := by unfold F crossoverSpatialDefectFrameFactor; positivity
    have hG : 0 ≤ G := Real.exp_nonneg _
    change ENNReal.ofReal (V₀*‖det' (R u) Y‖) ≤ (ENNReal.ofReal F*ENNReal.ofReal G)*(ENNReal.ofReal V₀*ENNReal.ofReal Q)
    calc
      _ = ENNReal.ofReal V₀*ENNReal.ofReal ‖det' (R u) Y‖ := ENNReal.ofReal_mul hOrd
      _ ≤ ENNReal.ofReal V₀*ENNReal.ofReal (F*G*Q) := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hSpec)
      _ = _ := by rw [ENNReal.ofReal_mul (mul_nonneg hF hG),ENNReal.ofReal_mul hF]; ac_rfl
  have hInner (u : J[l] → H[k]) (hu : u ∈ S) :
      ((∫⁻ Y in T, ENNReal.ofReal
        (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z' i) (R u) Y i ^ w‖*‖det' (R u) Y‖) ∂μ)/Z) ≤
      ENNReal.ofReal F*(g (R u)*((∫⁻ Y in T, m u Y ∂μ)/Z)) := by
    have h := setLIntegral_mono' (μ:=μ) hT (hPoint u hu)
    have hFin : ENNReal.ofReal F*g (R u) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hFin] at h
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (mul_le_mul' h le_rfl).trans_eq (by ac_rfl)
  change crossoverSpatialPhysicalJointRegularMass k l W z' det' r q ≤ _
  unfold crossoverSpatialPhysicalJointRegularMass crossoverSpatialOrdinaryRegularWeightedMass
  rw [mul_left_comm (ENNReal.ofReal F),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  refine setLIntegral_mono' hS fun u hu ↦ ?_
  change _ ≤ ENNReal.ofReal F*(ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R u i).trace.re))*
    (g (R u)*((∫⁻ Y in T, m u Y ∂μ)/Z)))
  exact (mul_le_mul' le_rfl (hInner u hu)).trans_eq (by ac_rfl)

set_option maxHeartbeats 7600000 in
theorem exists_crossoverSpatialPhysicalJointRegularMass_le (k : ℕ) {β τ θ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l W : ℕ}, 3 ≤ l+1 → b ≤ l+1 →
    ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (B D : M[k]) (a : J[l] → ℂ) (ε r ρ q : ℝ),
    Matrix.diagonal z = (ε:ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ ρ → ρ+Real.pi/(l+1:ℝ) ≤ d →
    q ≤ ρ^2 → (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ (U : N[k,l]), Uᴴ*U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U*Uᴴ+V*Vᴴ = 1 →
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ)^Fintype.card I[k]
    let z' (i : J[l]) (j : F[k]) := z j-(ε:ℂ)*a i
    let det (R : J[l] → M[k]) (Y : J[l] → U[k]) :=
      ginibreRingSpatialSpecialRadialFactor z (fun i => (ε:ℂ) • (B-a i • 1)) a ε V U R Y/Δ
    crossoverSpatialPhysicalJointRegularMass k l W z' det r q ≤
      ENNReal.ofReal (crossoverSpatialDefectFrameFactor x B D a ε τ θ K C) *
        crossoverSpatialOrdinaryRegularWeightedMass k l W z' r q C
          (crossoverShiftedWishartRadialEnergyWeight r A C) := by
  obtain ⟨b,hb,d,K,C,A,hd,hK,hC,hA,H⟩ :=
    exists_crossoverSpatialPhysicalJointRegularMass_le_with_angularReserve k (η:=0) le_rfl hβ hτ hθ
  refine ⟨b,hb,d,K,C,A,hd,hK,hC,hA,?_⟩
  intro l W
  simpa only [zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,add_zero] using H (l:=l) (W:=W)

end NHBandPoisson
