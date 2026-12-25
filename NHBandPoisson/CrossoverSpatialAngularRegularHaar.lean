module

public import NHBandPoisson.CrossoverSpatialAngularRegularMass

/-! The regular angular mass in the site Haar coordinates is the
closed-increment mass. The tangent normalization is decreasing in width. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))

theorem crossoverCompactAngularTangentVolume_antitone (k l : ℕ) :
    Antitone (crossoverCompactAngularTangentVolume k l) := by
  intro W₁ W₂ hW
  unfold crossoverCompactAngularTangentVolume
  refine mul_le_mul' le_rfl (pow_le_pow_left' (lintegral_mono fun y ↦ ?_) _)
  unfold ginibreScalarTangentFreeWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hW))
    (quadraticRingEnergy_nonneg (δ:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _)

theorem sum_ginibreRingAngularGap_eq_twice_totalStepEnergy {k l : ℕ} (Y : J[l] → U[k]) :
    (∑ i, ginibreRingAngularGap Y i) = 2*ginibreTotalStepEnergy (ginibreRingAngularIncrement Y) := by
  simp_rw [ginibreRingAngularGap_eq_energies]
  rw [Finset.sum_add_distrib]
  have h := Equiv.sum_comp (finRotate (l+1)).symm
    (fun i ↦ ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i))
  rw [h,ginibreTotalStepEnergy,two_mul]

theorem lintegral_crossoverSpatialAngularRegularHaar_eq {k l W : ℕ} (hl : 3 ≤ l+1)
    (q G : ℝ) :
    (∫⁻ Y : J[l] → U[k] in {Y | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q},
      ENNReal.ofReal (∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^(W-(k+1))) *
        ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i))
      ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) =
      crossoverCompactRetainedAngularMass k l W q (2*G) := by
  let A := {u : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (u i) < q}
  let I (Y : J[l] → U[k]) := ginibreRingAngularIncrement Y
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  let ν := ginibreClosedHaarIncrementMeasure (k+1) l
  let g (u : J[l] → U[k]) :=
    ENNReal.ofReal (∏ i, ‖(crossoverCompactAngularSiteOfIncrements u i).det‖^(W-(k+1))) *
      ENNReal.ofReal (Real.exp ((2*G)*ginibreTotalStepEnergy u))
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, {u | ginibreAngularStepEnergy (u i) < q} by ext u; simp [A]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  have hg : Measurable g := by
    unfold g
    apply Measurable.fun_mul
    · exact ((continuous_finsetProd _ fun i _ ↦
        ((continuous_crossoverCompactAngularSiteOfIncrements i).matrix_det.norm).pow _).measurable).ennreal_ofReal
    · exact ((measurable_ginibreTotalStepEnergy _ _).const_mul _).exp.ennreal_ofReal
  have hI : Measurable I := measurable_ginibreCyclicHeightIncrements
  have hForm (Y : J[l] → U[k]) : g (I Y) =
      ENNReal.ofReal (∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^(W-(k+1))) *
        ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i)) := by
    unfold g I
    simp_rw [ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hl Y]
    rw [sum_ginibreRingAngularGap_eq_twice_totalStepEnergy]
    congr 3 <;> ring
  change (∫⁻ Y in I ⁻¹' A, _ ∂μ) = ∫⁻ u in A, g u ∂ν
  simp_rw [← hForm]
  rw [← lintegral_indicator (hA.preimage hI),← lintegral_indicator hA]
  have hPoint (Y : J[l] → U[k]) : (I ⁻¹' A).indicator (fun Y ↦ g (I Y)) Y = A.indicator g (I Y) := by
    by_cases hy : I Y ∈ A <;> simp [hy]
  simp_rw [hPoint]
  calc
    _ = ∫⁻ x : Fin l → U[k], A.indicator g (ginibreClosedIncrements x)
      ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1))) :=
        lintegral_crossoverCompactHaar_height_eq_closedIncrements (k+1) l _ (hg.indicator hA)
    _ = _ := (lintegral_map (hg.indicator hA) (measurable_ginibreClosedIncrements l)).symm

theorem exists_crossoverSpatialAngularRegularHaar_div_le (k : ℕ)
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 ≤ G)
    (l W : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    ∃ q C : ℝ, 0 < q ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ q' : ℝ, q' ≤ q →
      ((∫⁻ Y : J[l n] → U[k] in {Y | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q'},
        ENNReal.ofReal (∏ i, ‖(ginibreRingRadialAngularFactor Y i).det‖^(W n-(k+1))) *
          ENNReal.ofReal (Real.exp (G*∑ i, ginibreRingAngularGap Y i))
        ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) /
          crossoverCompactAngularTangentVolume k (l n) (W n-(k+1))) ≤ ENNReal.ofReal C := by
  let L n := l n-1
  let V n := max (k+1) (W n)
  have hL : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [hl.eventually_ge_atTop (m+1)] with n hn
    unfold L
    omega
  have hV : Tendsto V atTop atTop := tendsto_atTop_mono (fun n ↦ le_max_right _ _) hW
  have hRatio' : Tendsto (fun n ↦ (L n+2:ℝ)/(V n:ℝ)) atTop (𝓝 τ) := by
    apply hRatio.congr'
    filter_upwards [hl.eventually_ge_atTop 1,hW.eventually_ge_atTop (k+1)] with n hln hwn
    have hEq : (L n:ℝ)+2 = (l n:ℝ)+1 := by
      have hNat : L n+2=l n+1 := by unfold L; omega
      exact_mod_cast hNat
    rw [hEq, show V n = W n from max_eq_right hwn]
  obtain ⟨q,C,hq,hC,Hmass⟩ := exists_crossoverCompactRetainedAngularMass_le_tangent
    k hτ (G:=2*G) (by positivity) L V hL hV (fun n ↦ le_max_left _ _) hRatio'
  refine ⟨q,C,hq,hC,?_⟩
  filter_upwards [Hmass,hl.eventually_ge_atTop 2,hW.eventually_ge_atTop (k+1)] with n hn hln hwn
  have he : 1+L n=l n := by unfold L; omega
  rw [he,show V n=W n from max_eq_right hwn] at hn
  intro q' hq'
  rw [lintegral_crossoverSpatialAngularRegularHaar_eq (show 3 ≤ l n+1 by omega)]
  apply ENNReal.div_le_of_le_mul
  have hSub : {u : J[l n] → U[k] | ∀ i, ginibreAngularStepEnergy (u i) < q'} ⊆
      {u : J[l n] → U[k] | ∀ i, ginibreAngularStepEnergy (u i) < q} := by
    intro u hu
    exact fun i ↦ (hu i).trans_le hq'
  refine (lintegral_mono_set hSub).trans (hn.trans ?_)
  exact mul_le_mul' le_rfl (crossoverCompactAngularTangentVolume_antitone k (l n) (Nat.sub_le ..))

end NHBandPoisson
