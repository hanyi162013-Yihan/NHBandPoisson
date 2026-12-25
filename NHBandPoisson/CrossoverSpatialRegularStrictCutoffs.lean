module

public import NHBandPoisson.CrossoverPhysicalSpatialRegularStrictMass
public import NHBandPoisson.CrossoverMicroscopicSchurCutoff

/-! Increasing either regular radius increases the exact mass. Increasing
the strict energy threshold decreases its tail. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "H[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "N[" k "," l "]" => Matrix (J[l] × F[k]) (Fin ((k+1)*l)) ℂ

theorem crossoverSpatialPhysicalJointRegularMass_mono {k l W : ℕ}
    (z : J[l] → F[k] → ℂ) (f : (J[l] → M[k]) → (J[l] → U[k]) → ℂ)
    {r₁ r₂ q₁ q₂ : ℝ} (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) :
    crossoverSpatialPhysicalJointRegularMass k l W z f r₁ q₁ ≤
      crossoverSpatialPhysicalJointRegularMass k l W z f r₂ q₂ := by
  let R (y : J[l] → H[k]) := fun i ↦ hermitianMatrixOfCoordinates (y i)
  let S (r : ℝ) := crossoverSpatialRadialProductCone (k+1) (l+1) ∩ {y | ∀ i, ‖R y i-1‖ ≤ r}
  let A (q : ℝ) := {Y : J[l] → U[k] | ∀ i, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) < q}
  have hS : S r₁ ⊆ S r₂ := fun y hy ↦ ⟨hy.1,fun i ↦ (hy.2 i).trans hr⟩
  have hA : A q₁ ⊆ A q₂ := fun Y hY i ↦ (hY i).trans_le hq
  unfold crossoverSpatialPhysicalJointRegularMass
  apply mul_le_mul' le_rfl
  refine (lintegral_mono fun y ↦ ?_).trans (lintegral_mono_set hS)
  exact mul_le_mul' le_rfl (ENNReal.div_le_div_right (lintegral_mono_set hA) _)

set_option maxHeartbeats 3600000 in
theorem crossoverSpatialPhysicalRegularStrictMass_mono {k l W : ℕ}
    (x : X[k,l]) (U : N[k,l]) (z : F[k] → ℂ) (a : J[l] → ℂ) (ε : ℝ)
    {r₁ r₂ q₁ q₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hq : q₁ ≤ q₂) (hs : s₂ ≤ s₁) :
    crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r₁ q₁ s₁ ≤
      crossoverSpatialPhysicalRegularStrictMass k l W x U z a ε r₂ q₂ s₂ := by
  unfold crossoverSpatialPhysicalRegularStrictMass
  apply mul_le_mul' le_rfl
  refine (lintegral_mono fun t ↦ mul_le_mul' le_rfl
    (crossoverSpatialPhysicalJointRegularMass_mono _ _ hr hq)).trans (lintegral_mono_set ?_)
  exact fun t ht ↦ hs.trans ht

/-- The physical normalization cancels the microscopic volume Jacobian
on every measurable Schur coordinate region. -/
theorem lintegral_complexCoordinateScale_restrict_eq
    {I : Type*} [Fintype I] (N : ℝ) (hN : 0<N)
    (f : (I→ℂ)→ℝ≥0∞) (hf : Measurable f)
    (E : Set (I→ℂ)) (hE : MeasurableSet E) :
    let σ := (((Real.sqrt N)⁻¹:ℝ):ℂ)
    (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card I*
      (∫⁻ t in (fun t : I→ℂ ↦ σ • t) ⁻¹' E,f (σ • t)) =
        (ENNReal.ofReal (N/Real.pi))^Fintype.card I*(∫⁻ t in E,f t) := by
  intro σ
  let m := Fintype.card I
  have hσ : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN)
  have hσc : σ ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hScale : Measurable (fun u : I→ℂ ↦ σ • u) := (continuous_id.const_smul σ).measurable
  have hBound := lintegral_complexCoordinateScale σ hσc (hf.indicator hE)
  have hInt : (∫⁻ u in (fun t : I→ℂ ↦ σ • t) ⁻¹' E,f (σ • u)) =
      ∫⁻ u,E.indicator f (σ • u) := by
    rw [← lintegral_indicator (hE.preimage hScale)]
    rfl
  have hσ₂ : ‖σ‖^2 = N⁻¹ := by
    dsimp only [σ]
    rw [Complex.norm_real, Real.norm_of_nonneg hσ.le, inv_pow, Real.sq_sqrt hN.le]
  have hFactor : (ENNReal.ofReal (Real.pi⁻¹))^m =
      (ENNReal.ofReal (N/Real.pi))^m*(ENNReal.ofReal (‖σ‖^2))^m := by
    have hEq : (N/Real.pi)*N⁻¹=Real.pi⁻¹ := by
      rw [div_eq_mul_inv,mul_comm N,mul_assoc,mul_inv_cancel₀ hN.ne',mul_one]
    rw [hσ₂,← mul_pow,← ENNReal.ofReal_mul (by positivity : 0≤N/Real.pi),hEq]
  change (ENNReal.ofReal (Real.pi⁻¹))^m*(_ : ℝ≥0∞) =
    (ENNReal.ofReal (N/Real.pi))^m*_
  rw [hInt,hFactor,mul_assoc,← ENNReal.ofReal_pow (sq_nonneg _),← hBound,lintegral_indicator hE]

end NHBandPoisson
