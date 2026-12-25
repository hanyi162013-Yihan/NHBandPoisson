module

public import NHBandPoisson.CrossoverSpatialMixedDefectLimit
public import NHBandPoisson.CrossoverSpatialShiftedWishartDensity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The absolute ordinary spatial flag contribution on the defect
event is compared directly with the normalized mixed envelope. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)

theorem measurable_crossoverWishartRadiusDefectSites_comp {k l : ℕ} (r : ℝ)
    (f : Finset J[l] → ℝ≥0∞) :
    Measurable (fun R : J[l] → M[k] => f (crossoverWishartRadiusDefectSites r R)) := by
  classical
  let _ : MeasurableSpace (Finset J[l]) := ⊤
  have hSites : Measurable (crossoverWishartRadiusDefectSites (k := k+1) (l := l) r) := by
    apply measurable_to_countable'
    intro S
    rw [show crossoverWishartRadiusDefectSites (k := k+1) (l := l) r ⁻¹' {S} =
        ⋂ i : J[l], {R | i ∈ S ↔ r < ‖R i-1‖} by
      ext R
      simp only [mem_preimage,mem_singleton_iff,mem_iInter,mem_ofPred_eq,Finset.ext_iff,
        crossoverWishartRadiusDefectSites,Finset.mem_filter,Finset.mem_univ,true_and,
        crossoverWishartRadiusDefect]
      exact forall_congr' (fun _ => Iff.comm)]
    apply MeasurableSet.iInter
    intro i
    have h : MeasurableSet {R : J[l] → M[k] | r < ‖R i-1‖} :=
      measurableSet_lt measurable_const ((measurable_pi_apply i).sub_const _).norm
    by_cases hi : i ∈ S
    · simpa only [hi,true_iff] using h
    · rw [show {R : J[l] → M[k] | i ∈ S ↔ r < ‖R i-1‖} =
        {R : J[l] → M[k] | r < ‖R i-1‖}ᶜ by ext R; simp [hi]]
      exact h.compl
  exact (Measurable.of_discrete (f := f)).comp hSites

theorem posSemidef_sub_half_of_norm_sub_one_le_half {k : ℕ} (R : M[k]) (hR : R.IsHermitian)
    (h : ‖R-1‖ ≤ 1/2) : (R-(1/2:ℂ) • (1:M[k])).PosSemidef := by
  let D := R-1
  have hD : ‖D‖ ≤ 1/2 := h
  have hSelf : IsSelfAdjoint (-D) := ((hR.sub Matrix.isHermitian_one).isSelfAdjoint).neg
  have hP := Matrix.le_iff.mp (hSelf.le_algebraMap_norm_self)
  rw [norm_neg, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hP
  have hQ : ((1/2-‖D‖:ℝ) • (1:M[k])).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hD)
  have he : ((1/2-‖D‖:ℝ) • (1:M[k])) + (‖D‖ • (1:M[k])+D) = R-(1/2:ℂ) • (1:M[k]) := by
    unfold D
    rw [sub_smul]
    have hhalf : (1/2:ℝ) • (1:M[k]) = (1/2:ℂ) • (1:M[k]) := by
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      push_cast
      rfl
    rw [hhalf]
    module
  exact he ▸ hQ.add hP

noncomputable def crossoverSpatialOrdinaryDefectKernel {k l : ℕ} (W p : ℕ)
    (z : J[l] → F[k] → ℂ) (r ρ q H G : ℝ) (R : J[l] → M[k]) (Y : J[l] → U[k]) : ℝ≥0∞ := by
  classical
  let S := crossoverWishartRadiusDefectSites r R
  let A := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
  let T := crossoverAngularRadiusDefectSites ρ Y
  exact if S.Nonempty ∨ A.Nonempty then
    ENNReal.ofReal (‖∏ i, (ginibreRingOrdinaryRedistributedFactor (z i) R Y i)^W‖ *
      (∏ i ∈ S, (H*(1+‖R i‖))^p) * ((H*(2+r))^p)^T.card *
      Real.exp (G*∑ i, ginibreRingAngularGap Y i))
    else 0

noncomputable def crossoverSpatialOrdinaryDefectMass (k l W p : ℕ) (z : J[l] → F[k] → ℂ)
    (r ρ q H G : ℝ) : ℝ≥0∞ :=
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ) * ∑ i, (R x i).trace.re)) *
        ((∫⁻ Y : J[l] → U[k], crossoverSpatialOrdinaryDefectKernel w p z r ρ q H G (R x) Y ∂η) /
          crossoverCompactAngularTangentVolume k l w)

noncomputable def crossoverSpatialOrdinaryDefectWeightedMass (k l W p : ℕ) (z : J[l] → F[k] → ℂ)
    (r ρ q H G : ℝ) (g : (J[l] → M[k]) → ℝ≥0∞) : ℝ≥0∞ :=
  let w := W-(k+1)
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let R (x : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
  (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1) *
    ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
      ENNReal.ofReal (Real.exp (-(W:ℝ) * ∑ i, (R x i).trace.re)) *
        (((∫⁻ Y : J[l] → U[k], crossoverSpatialOrdinaryDefectKernel w p z r ρ q H G (R x) Y ∂η) /
          crossoverCompactAngularTangentVolume k l w) * g (R x))

theorem crossoverSpatialOrdinaryDefectWeightedMass_one (k l W p : ℕ)
    (z : J[l] → F[k] → ℂ) (r ρ q H G : ℝ) :
    crossoverSpatialOrdinaryDefectWeightedMass k l W p z r ρ q H G (fun _ => 1) =
      crossoverSpatialOrdinaryDefectMass k l W p z r ρ q H G := by
  simp only [crossoverSpatialOrdinaryDefectWeightedMass,crossoverSpatialOrdinaryDefectMass,mul_one]

set_option maxHeartbeats 8500000 in
theorem crossoverSpatialOrdinaryDefectWeightedMass_le_mixed {k l W p : ℕ} (hL : 3 ≤ l+1) (hW : k+1 ≤ W)
    (z : J[l] → F[k] → ℂ) {e Q c σ r ρ q H G : ℝ}
    (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e) (heQ : e^2 ≤ Q) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1/2) (hρ : 0 ≤ ρ) (hqρ : q ≤ ρ^2) (hq₁ : q ≤ (3/4:ℝ)^2)
    (hc : 0 ≤ c) (hc₀ : c ≤ ((1/2)/(1/2+Q))^(k+1)*Real.exp (-(8*(k+1:ℝ)^2)/18)/18)
    (hσ : 0 ≤ σ)
    (hCost : (H*(2+r))^p ≤ Real.exp (σ*((W-(k+1):ℕ):ℝ)*ρ^2))
    (g : (J[l] → M[k]) → ℝ≥0∞) (hg : Measurable g) :
    let w := W-(k+1)
    let Δ := ((e^2:ℝ):ℂ) • (1:M[k])
    crossoverSpatialOrdinaryDefectWeightedMass k l W p z r ρ q H G g ≤
      ENNReal.ofReal (Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*w*e^2) +
        (l+1:ℝ)*(W:ℝ)*(k+1:ℝ)*e^2)) *
        crossoverSpatialMixedDefectWeightedMass k l W p Δ r H (c*(w:ℝ)*(8*(k+1:ℝ)^2)) (c-σ) q G g := by
  classical
  intro w Δ
  let η := Measure.pi (fun _ : J[l] => complexUnitaryHaar (Fin (k+1)))
  let Θ := crossoverCompactAngularTangentVolume k l w
  let t := c*(w:ℝ)*(8*(k+1:ℝ)^2)
  let E := ENNReal.ofReal (Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*w*e^2)))
  let C := (ginibreScaledWishartDensityConstant (W:ℝ) (k+1) w)^(l+1)
  let R (x : J[l] → H[k]) := fun i => hermitianMatrixOfCoordinates (x i)
  let F (A : J[l] → M[k]) :=
    ((∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (A i))*g A) *
      ((∫⁻ Y : J[l] → U[k], crossoverSpatialAngularDefectEnvelope
        (crossoverWishartRadiusDefectSites r A) w (c-σ) q G Y ∂η) / Θ)
  have hF : Measurable F := by
    apply Measurable.mul
    · exact (Finset.measurable_fun_prod _ fun i _ =>
        (measurable_crossoverWishartRadiusDefectWeightWithPenalty _ _ _ _).comp (measurable_pi_apply i)).mul hg
    · exact measurable_crossoverWishartRadiusDefectSites_comp r
        (fun S => (∫⁻ Y : J[l] → U[k], crossoverSpatialAngularDefectEnvelope S w (c-σ) q G Y ∂η) / Θ)
  let X (A : J[l] → M[k]) := ENNReal.ofReal (∏ i, (A i+Δ).det.re^w)
  have hPoint (x : J[l] → H[k]) (hx : x ∈ crossoverSpatialRadialProductCone (k+1) (l+1)) :
      ((∫⁻ Y : J[l] → U[k], crossoverSpatialOrdinaryDefectKernel w p z r ρ q H G (R x) Y ∂η) / Θ) * g (R x) ≤
        E * X (R x) * F (R x) := by
    let A := R x
    let S := crossoverWishartRadiusDefectSites r A
    let f := crossoverSpatialAngularDefectEnvelope (k := k) S w (c-σ) q G
    let U := ∏ i, crossoverWishartRadiusDefectWeightWithPenalty r H t p (A i)
    have hPSD (i : J[l]) : (A i).PosSemidef := (posDef_of_mem_crossoverSpatialRadialProductCone hx i).posSemidef
    have hCone (i : J[l]) (hi : i ∉ S) : (A i-(1/2:ℂ) • (1:M[k])).PosSemidef := by
      apply posSemidef_sub_half_of_norm_sub_one_le_half (A i) (hPSD i).isHermitian
      refine (le_of_not_gt (a := ‖A i-1‖) (b := r) ?_).trans hr₁
      simpa [S,crossoverWishartRadiusDefectSites,crossoverWishartRadiusDefect] using hi
    have hLoc (Y : J[l] → U[k]) :
        crossoverSpatialOrdinaryDefectKernel w p z r ρ q H G A Y ≤ (E*X A*U)*f Y := by
      let T := crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)
      by_cases hy : S.Nonempty ∨ T.Nonempty
      · have hHalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
        have h := ofReal_norm_prod_ginibreRingSpatialOrdinary_with_cut_envelope (p := p) hL w z A Y
          he hz (d := 1/2) (G := G) (by norm_num) heQ hPSD hH hr hr₁ hρ hqρ hq₁ hc hc₀ hσ hCost
          (by simpa only [hHalf] using hCone)
        have hX (i : J[l]) : (A i+Δ).PosSemidef :=
          (hPSD i).add (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨sq_nonneg e,rfl⟩))
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
          pow_nonneg (Complex.nonneg_iff.mp (hX i).det_nonneg).1 _)] at h
        simp only [crossoverSpatialOrdinaryDefectKernel, f, crossoverSpatialAngularDefectEnvelope,
          S, T, ite_eq_left hy, crossoverSpatialAngularSectorEnvelope]
        exact h.trans_eq (by unfold E X U t; ac_rfl)
      · simp only [crossoverSpatialOrdinaryDefectKernel, S, T, ite_eq_right hy]
        exact bot_le
    have hU : U ≠ ⊤ := ENNReal.prod_ne_top fun i _ => by
      unfold crossoverWishartRadiusDefectWeightWithPenalty
      split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.one_ne_top
    have hCX : E*X A*U ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hU
    have hI := lintegral_mono (μ := η) hLoc
    rw [lintegral_const_mul' _ _ hCX] at hI
    rw [div_eq_mul_inv]
    refine (mul_le_mul' (mul_le_mul' hI le_rfl) le_rfl).trans_eq ?_
    change (((E*X A*U)*∫⁻ Y, f Y ∂η) * Θ⁻¹) * g A =
      E*X A*((U*g A)*((∫⁻ Y, f Y ∂η)/Θ))
    simp only [div_eq_mul_inv]
    ac_rfl
  let T := ENNReal.ofReal (Real.exp ((l+1:ℝ)*(W:ℝ)*(k+1:ℝ)*e^2))
  have hWd : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hDensity := lintegral_crossoverSpatialShiftedDetMajorant_le (k+1) w (l+1) hWd e F hF
  have hShift : k+1+w = W := by unfold w; omega
  simp only [hShift, Nat.cast_add, Nat.cast_one] at hDensity
  change _ ≤ T*crossoverSpatialMixedDefectWeightedMass k l W p Δ r H t (c-σ) q G g at hDensity
  have hM : crossoverSpatialOrdinaryDefectWeightedMass k l W p z r ρ q H G g ≤
      E * (C * ∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1),
        ENNReal.ofReal (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) * X (R x) * F (R x)) := by
    change C*(∫⁻ x in crossoverSpatialRadialProductCone (k+1) (l+1), ENNReal.ofReal
      (Real.exp (-(W:ℝ)*∑ i, (R x i).trace.re)) * _) ≤ _
    rw [mul_left_comm E C, ← lintegral_const_mul' E _ ENNReal.ofReal_ne_top]
    apply mul_le_mul' le_rfl
    apply setLIntegral_mono' (measurableSet_crossoverSpatialRadialProductCone _ _)
    intro x hx
    exact (mul_le_mul' le_rfl (hPoint x hx)).trans_eq (by ac_rfl)
  refine hM.trans ((mul_le_mul' le_rfl hDensity).trans_eq ?_)
  rw [← mul_assoc]
  unfold E T t
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]

set_option maxHeartbeats 8500000 in
theorem crossoverSpatialOrdinaryDefectMass_le_mixed {k l W p : ℕ} (hL : 3 ≤ l+1) (hW : k+1 ≤ W)
    (z : J[l] → F[k] → ℂ) {e Q c σ r ρ q H G : ℝ}
    (he : 0 ≤ e) (hz : ∀ i j, ‖z i j‖ ≤ e) (heQ : e^2 ≤ Q) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hr₁ : r ≤ 1/2) (hρ : 0 ≤ ρ) (hqρ : q ≤ ρ^2) (hq₁ : q ≤ (3/4:ℝ)^2)
    (hc : 0 ≤ c) (hc₀ : c ≤ ((1/2)/(1/2+Q))^(k+1)*Real.exp (-(8*(k+1:ℝ)^2)/18)/18)
    (hσ : 0 ≤ σ)
    (hCost : (H*(2+r))^p ≤ Real.exp (σ*((W-(k+1):ℕ):ℝ)*ρ^2)) :
    let w := W-(k+1)
    let Δ := ((e^2:ℝ):ℂ) • (1:M[k])
    crossoverSpatialOrdinaryDefectMass k l W p z r ρ q H G ≤
      ENNReal.ofReal (Real.exp (4*(k+1:ℝ)^2*((l+1:ℝ)*w*e^2) +
        (l+1:ℝ)*(W:ℝ)*(k+1:ℝ)*e^2)) *
        crossoverSpatialMixedDefectMass k l W p Δ r H (c*(w:ℝ)*(8*(k+1:ℝ)^2)) (c-σ) q G := by
  intro w Δ
  simpa only [crossoverSpatialOrdinaryDefectWeightedMass_one,crossoverSpatialMixedDefectWeightedMass,
    crossoverSpatialMixedDefectMass,mul_one] using
    crossoverSpatialOrdinaryDefectWeightedMass_le_mixed (p := p) (G := G) hL hW z he hz heQ hH
      hr hr₁ hρ hqρ hq₁ hc hc₀ hσ hCost (fun _ => 1) measurable_const

end NHBandPoisson
