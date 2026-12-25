module

public import NHBandPoisson.CrossoverSpatialMicroscopicStrictMass
public import NHBandPoisson.CrossoverSourcePositiveMassCross

/-! A fixed anchored height bound turns the strict Schur tail into an
ordinary microscopic coordinate tail. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

theorem norm_ginibreFramePhysicalPrefix_le_anchored_height {k l : ℕ}
    (x : X[k,l]) {H : ℝ} (hH : 0 ≤ H)
    (hFrame : ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H)
    (i : J[l]) :
    ‖ginibreFramePhysicalPrefix x i‖ ≤ Real.sqrt (k+1:ℝ)*H^2 := by
  change ‖(ginibreFrameMassRoot l (ginibreFrameAnchoredPrefix x))⁻¹ * ginibreFrameAnchoredPrefix x i‖ ≤ _
  have hG := (le_max_left _ _).trans (hFrame i)
  have hGi j := (le_max_right _ _).trans (hFrame j)
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_ginibreSourcePositive_massRoot_inv_le x hGi) hG
    (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hH)).trans_eq ?_)
  ring

theorem ginibreCanonicalMicroscopicSchur_energy_ge_of_not_mem_ball {k l : ℕ}
    (x : X[k,l]) {H b : ℝ} (hH : 0 < H) (hb : 0 ≤ b)
    (hFrame : ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H)
    (ξ : F[k] → ℂ) (u : P[k] → ℂ) {W : ℝ} (hW : 0 < W)
    (hu : u ∉ Metric.closedBall (0 : P[k] → ℂ) b) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    (b/(Real.sqrt (k+1:ℝ)*H^2))^2 ≤
      W*ginibreRingPhysicalSchurCost x ((ε:ℂ) • schurFlagUpperOfSpectral ξ u) := by
  intro ε
  have hju : ∃ j, b < ‖u j‖ := by
    by_contra! h
    exact hu (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hb).mpr h))
  obtain ⟨j,hj⟩ := hju
  let R := Real.sqrt (k+1:ℝ)*H^2
  have hR : 0 < R := mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hH)
  calc
    _ ≤ (‖u j‖/R)^2 := pow_le_pow_left₀ (div_nonneg hb hR.le) (div_le_div_of_nonneg_right hj.le hR.le) 2
    _ ≤ _ := ginibreCanonicalMicroscopicSchur_coordinate_energy_le x hR
      (norm_ginibreFramePhysicalPrefix_le_anchored_height x hH.le hFrame) ξ u hW j

theorem crossoverSpatialPhysicalRegularStrictMass_bounds_microscopic_tail (k l W : ℕ) (hW : 0 < W)
    (x : X[k,l]) {H b : ℝ} (hH : 0 < H) (hb : 0 ≤ b)
    (hFrame : ∀ i, max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖ ≤ H)
    (U : N[k,l]) (ξ : F[k] → ℂ) (a : J[l] → ℂ) (r q : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (j : F[k]) := (ε:ℂ)*ξ j
    let s := (b/(Real.sqrt (k+1:ℝ)*H^2))^2
    (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card P[k] *
      (∫⁻ u in (Metric.closedBall (0 : P[k] → ℂ) b)ᶜ,
        crossoverSpatialRegularRadialAngularLIntegral k l W
          (fun R Y ↦ ENNReal.ofReal ‖crossoverSpatialPhysicalPinWeight W x U ξ
            (schurFlagUpperOfSpectral ξ u) a R Y‖) r q) ≤
      crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r q s := by
  intro ε z s
  rw [crossoverSpatialPhysicalRegularStrictMass_eq_microscopic k l W hW x U ξ a r q s]
  apply mul_le_mul' le_rfl
  apply lintegral_mono_set
  exact fun u hu ↦ ginibreCanonicalMicroscopicSchur_energy_ge_of_not_mem_ball x hH hb hFrame
    ξ u (Nat.cast_pos.mpr hW) hu

end NHBandPoisson
