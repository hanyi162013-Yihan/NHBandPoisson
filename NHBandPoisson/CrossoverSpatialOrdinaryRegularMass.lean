module

public import NHBandPoisson.CrossoverSpatialAngularRegularHaar
public import NHBandPoisson.CrossoverSpatialOrdinaryIntactWeight
public import NHBandPoisson.CrossoverSpatialShiftedWishartDensity
public import NHBandPoisson.CrossoverCompactSpatialSectorSupport
public import NHBandPoisson.CrossoverShiftedWishartClippedMoments

/-! On the retained radial and angular chart the ordinary determinant
is bounded by the exact Wishart law and the intact angular weight. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)

def crossoverSpatialOrdinaryRegularWeightedMass (k l W : ℕ) (z : J[l] → F[k] → ℂ)
    (r q G : ℝ) (g : (J[l] → M[k]) → ℝ≥0∞) : ℝ≥0∞ :=
  let w := W-(k+1)
  let R (x : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (x i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩
    {x | ∀ i, ‖R x i-1‖ ≤ r}
  let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) *
      (g (R x) * ((∫⁻ Y in A, ENNReal.ofReal
          (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖) *
          ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i)) ∂μ) /
        crossoverCompactAngularTangentVolume k l w))

set_option maxHeartbeats 7700000 in
theorem crossoverSpatialOrdinaryRegularWeightedMass_le {k l W : ℕ}
    (hL : 3 ≤ l+1) (hW : 0 < W) (hRank : k+1 ≤ W)
    (z : J[l] → F[k] → ℂ) {r q G e C : ℝ}
    (hr : r ≤ 1/2) (hq : q ≤ (3/4:ℝ)^2) (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e)
    (g : (J[l] → M[k]) → ℝ≥0∞) (hg : Measurable g) :
    let w := W-(k+1)
    let A := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
    let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
    ((∫⁻ Y in A, ENNReal.ofReal (∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^w) *
          ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i)) ∂μ) /
      crossoverCompactAngularTangentVolume k l w) ≤ ENNReal.ofReal C →
    crossoverSpatialOrdinaryRegularWeightedMass k l W z r q G g ≤
      ENNReal.ofReal (C*Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*w*e^2))) *
        ∫⁻ R, g R ∂Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1)) := by
  intro w A μ hAngular
  let R (x : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (x i)
  let S := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {x | ∀ i, ‖R x i-1‖ ≤ r}
  let D (x : J[l] → H[k]) := ENNReal.ofReal (∏ i, (R x i).det.re^w)
  let E := Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*w*e^2))
  let B (Y : J[l] → U[k]) := ENNReal.ofReal (∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^w) *
    ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i))
  let Z := crossoverCompactAngularTangentVolume k l w
  let K := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  have hS : MeasurableSet S := by
    apply (measurableSet_crossoverSpatialRadialProductCone _ _).inter
    rw [show {x : J[l] → H[k] | ∀ i, ‖R x i-1‖ ≤ r} =
      ⋂ i, {x | ‖R x i-1‖ ≤ r} by ext x; simp]
    apply MeasurableSet.iInter
    intro i
    have hR : Continuous (fun x : J[l] → H[k] ↦ R x i) :=
      (continuous_hermitianMatrixOfCoordinates (k+1)).comp (continuous_apply i)
    exact measurableSet_le ((hR.sub continuous_const).norm.measurable) measurable_const
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {Y | ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
      by ext Y; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_ginibreAngularStepEnergy.comp
      ((measurable_pi_apply i).comp (measurable_ginibreCyclicHeightIncrements (G:=U[k])))) measurable_const
  have hFactor : ENNReal.ofReal (C*E) = ENNReal.ofReal C*ENNReal.ofReal E :=
    ENNReal.ofReal_mul' (Real.exp_nonneg _)
  have hPoint (x : J[l] → H[k]) (hx : x ∈ S) (Y : J[l] → U[k]) (hY : Y ∈ A) :
      ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖) *
        ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i)) ≤
      (ENNReal.ofReal E*D x)*B Y := by
    have hPSD (i : J[l]) : (R x i).PosSemidef :=
      (posDef_of_mem_crossoverSpatialRadialProductCone hx.1 i).posSemidef
    have hStep (i : J[l]) : ‖(Y (finRotate (l+1) i)).val-(Y i).val‖ ≤ 3/4 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      exact (norm_sq_unitary_sub_le_angularStepEnergy _ _).trans ((hY i).le.trans hq)
    have hPrev (i : J[l]) : ‖(Y ((finRotate (l+1)).symm i)).val-(Y i).val‖ ≤ 3/4 := by
      rw [norm_sub_rev]
      simpa only [Equiv.apply_symm_apply] using hStep ((finRotate (l+1)).symm i)
    have hP := Finset.prod_le_prod₀ (s:=Finset.univ) (fun (i : J[l]) _ ↦
      pow_nonneg (norm_nonneg (ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i)) w)
      (fun i _ ↦ norm_ginibreRingSpatialOrdinary_pow_le_intact_weight hL w (z i) (R x) Y i
        he (hz i) (hPSD i) ((hx.2 i).trans hr) (hPrev i) (hStep i))
    simp only [norm_prod,norm_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,← Real.exp_nat_mul] at hP ⊢
    have hExp : Real.exp ((↑(l+1):ℝ)*(4*(k+1:ℝ)^2*((w:ℝ)*e^2))) = E := by
      unfold E
      congr 1
      push_cast
      ring
    rw [hExp] at hP
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hP) le_rfl).trans_eq ?_
    have hDet : 0 ≤ ∏ i, (R x i).det.re^w :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (Complex.nonneg_iff.mp (hPSD i).det_nonneg).1 _
    unfold D B
    have hYDet : 0 ≤ ∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^w :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
    rw [ENNReal.ofReal_mul (mul_nonneg hDet hYDet),ENNReal.ofReal_mul hDet]
    ac_rfl
  have hR (x : J[l] → H[k]) (hx : x ∈ S) :
      ((∫⁻ Y in A, ENNReal.ofReal (‖∏ i, ginibreRingOrdinaryRedistributedFactor (z i) (R x) Y i ^ w‖) *
        ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i)) ∂μ)/Z) ≤
      ENNReal.ofReal (C*E)*D x := by
    have h := setLIntegral_mono' (μ:=μ) hA (hPoint x hx)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)] at h
    rw [div_eq_mul_inv]
    refine (mul_le_mul' h le_rfl).trans ?_
    rw [mul_assoc,← div_eq_mul_inv, hFactor]
    exact (mul_le_mul' le_rfl hAngular).trans_eq (by unfold D; ac_rfl)
  have hWishart := lintegral_crossoverSpatialShiftedDetMajorant_le
    (k+1) w (l+1) (Nat.cast_pos.mpr hW : 0 < (W:ℝ)) 0 g hg
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),Complex.ofReal_zero,zero_smul,add_zero,sub_zero,
    mul_zero,Real.exp_zero,ENNReal.ofReal_one,one_mul] at hWishart
  rw [show k+1+w=W from by unfold w; omega,
    show (fun A : M[k] ↦ A) = id from rfl,Measure.map_id] at hWishart
  change K*(∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
    ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re))*D x*g (R x)) ≤ _ at hWishart
  refine le_trans ?_ (mul_le_mul' le_rfl hWishart)
  unfold crossoverSpatialOrdinaryRegularWeightedMass
  change K*(∫⁻ x in S, _) ≤ ENNReal.ofReal (C*E)*(K*(∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
    ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re))*D x*g (R x)))
  rw [mul_left_comm (ENNReal.ofReal (C*E)),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul' le_rfl
  refine (setLIntegral_mono' hS fun x hx ↦ ?_).trans (lintegral_mono_set inter_subset_left)
  exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hR x hx))).trans_eq (by ac_rfl)

set_option maxHeartbeats 5600000 in
theorem exists_crossoverSpatialOrdinaryRegularMass_with_radialEnergy_le (k : ℕ)
    {τ r G A B M : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hr₀ : r ≤ 1/2)
    (hG : 0 ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hM : 0 ≤ M)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ q > 0, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ (e : ℕ → ℝ) (z : (n : ℕ) → J[l n] → F[k] → ℂ),
      (∀ᶠ n in atTop, 0 ≤ e n ∧ (∀ i j, ‖z n i j‖ ≤ e n) ∧ (W n:ℝ)*(l n+1:ℝ)*(e n)^2 ≤ M) →
      ∀ q' : ℝ, q' ≤ q →
      ∀ᶠ n in atTop, crossoverSpatialOrdinaryRegularWeightedMass k (l n) (W n) (z n)
        r q' G (crossoverShiftedWishartRadialEnergyWeight r A B) ≤ K := by
  obtain ⟨q,C,hq,hC,HA⟩ := exists_crossoverSpatialAngularRegularHaar_div_le k hτ hG l W hl hW hRatio
  obtain ⟨W₀,D,hD,HR⟩ := exists_lintegral_crossoverShiftedWishartRadialEnergyWeight_le
    (k+1) (Nat.succ_pos k) (r:=r) (H:=τ+1) (S:=0) hr hA hB
  let Q := C*Real.exp (4*(k+1:ℝ)^2*M)
  refine ⟨min q ((3/4:ℝ)^2),lt_min hq (by norm_num),ENNReal.ofReal Q*D,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD,?_⟩
  intro e z hz q' hq'
  filter_upwards [HA,hz,hl.eventually_ge_atTop 2,hW.eventually_ge_atTop (max W₀ (k+1)),
    hRatio.eventually_le_const (lt_add_one τ)] with n hAng hSource hLn hWn hAsp
  have hN : k+1 ≤ W n := (le_max_right _ _).trans hWn
  have hWp : 0 < W n := (Nat.succ_pos k).trans_le hN
  let w := W n-(k+1)
  have hw : (w:ℝ) ≤ W n := by exact_mod_cast Nat.sub_le ..
  have hScale : (l n+1:ℝ)*w*(e n)^2 ≤ M := by
    calc
      _ ≤ (l n+1:ℝ)*(W n:ℝ)*(e n)^2 := by gcongr
      _ = (W n:ℝ)*(l n+1:ℝ)*(e n)^2 := by ring
      _ ≤ _ := hSource.2.2
  have hRad := HR ((le_max_left _ _).trans hWn) hAsp (0 : M[k])
    (by simpa using (half_pos hr).le) (by simp) (by simp)
  have hRad' : (∫⁻ R, crossoverShiftedWishartRadialEnergyWeight r A B R
      ∂Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))) ≤ D := by
    simpa only [sub_zero,show (fun R : M[k] ↦ R) = id from rfl,Measure.map_id] using hRad
  have h := crossoverSpatialOrdinaryRegularWeightedMass_le
    (show 3 ≤ l n+1 by omega) hWp hN (z n) hr₀ (hq'.trans (min_le_right _ _)) hSource.1 hSource.2.1
    _ (measurable_crossoverShiftedWishartRadialEnergyWeight r A B) (hAng q' (hq'.trans (min_le_left _ _)))
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hRad')
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hScale (by positivity))

end NHBandPoisson
