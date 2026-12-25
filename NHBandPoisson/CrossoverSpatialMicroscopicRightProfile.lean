module

public import NHBandPoisson.CrossoverCanonicalMicroscopicCoordinates
public import NHBandPoisson.CrossoverSpatialPhysicalComplement
public import NHBandPoisson.SchurFlagSpatialProfileGram

/-! Right-profile marks depend on the microscopic triangular chart and
the block Gram field. Rescaling the spectral and Schur coordinates
does not change the normalized mark. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "P[" k "]" => FlagLowerEntry (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

theorem schurFlagTriangularEigenvector_microscopic_scale (k : ℕ)
    (c : ℂ) (ξ : F[k] → ℂ) (u : P[k] → ℂ) (j : F[k]) :
    schurFlagTriangularEigenvector (fun i ↦ c*ξ i) (c • u) j =
      c^k • schurFlagTriangularEigenvector ξ u j := by
  unfold schurFlagTriangularEigenvector
  rw [schurFlagUpperOfSpectral_scale, ← smul_smul, ← smul_sub, Matrix.adjugate_smul]
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  rfl

theorem schurFlagRightBlockMassProfile_microscopic_scale {k l W m : ℕ}
    (d : F[k] ⊕ Fin m ≃ Site W (l+1))
    (U : ComplexUnitary (F[k] ⊕ Fin m)) {c : ℂ} (hc : c ≠ 0)
    (ξ : F[k] → ℂ) (u : P[k] → ℂ) (j : F[k]) :
    schurFlagRightBlockMassProfile d U (fun i ↦ c*ξ i) (c • u) j =
      schurFlagRightBlockMassProfile d U ξ u j := by
  let e := schurFlagLiftedEigenvector U ξ u j
  have hScale : schurFlagLiftedEigenvector U (fun i ↦ c*ξ i) (c • u) j = c^k • e := by
    unfold schurFlagLiftedEigenvector e
    rw [schurFlagTriangularEigenvector_microscopic_scale, Matrix.mulVec_smul]
    rfl
  funext i
  unfold schurFlagRightBlockMassProfile
  simp only [hScale, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [← mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (pow_ne_zero _ hc)))]

def crossoverSpatialMicroscopicRightProfile (k l : ℕ) (x : X[k,l]) (ξ : F[k] → ℂ)
    (u : P[k] → ℂ) (j : F[k]) (i : J[l]) : ℝ :=
  let e := schurFlagTriangularEigenvector ξ u j
  let Q := crossoverSpatialPhysicalAmplitudeFrame x
  let B := ginibreRingBlockRows Q i
  (l+1:ℝ)*(star e ⬝ᵥ ((Bᴴ*B) *ᵥ e)).re / ∑ a, ‖e a‖^2

theorem schurFlagRightBlockMassProfile_eq_crossoverSpatialMicroscopicRightProfile {k l W m : ℕ}
    (d : F[k] ⊕ Fin m ≃ Site W (l+1))
    (U : ComplexUnitary (F[k] ⊕ Fin m)) {c : ℂ} (hc : c ≠ 0)
    (x : X[k,l]) (ξ : F[k] → ℂ) (u : P[k] → ℂ) (j : F[k])
    (hGram : ∀ i, schurFlagRingBlockMass d (schurFlagUnitaryColumns U) i =
      let Q := crossoverSpatialPhysicalAmplitudeFrame x
      let B := ginibreRingBlockRows Q i
      Bᴴ*B) :
    schurFlagRightBlockMassProfile d U (fun i ↦ c*ξ i) (c • u) j =
      crossoverSpatialMicroscopicRightProfile k l x ξ u j := by
  rw [schurFlagRightBlockMassProfile_microscopic_scale d U hc]
  funext i
  rw [schurFlagRightBlockMassProfile_eq_gram_quadratic]
  rw [hGram i]
  simp only [crossoverSpatialMicroscopicRightProfile,Nat.cast_succ]

theorem measurable_crossoverSpatialMicroscopicRightProfile (k l : ℕ) (ξ : F[k] → ℂ) (j : F[k]) :
    Measurable (fun p : X[k,l] × (P[k] → ℂ) ↦ crossoverSpatialMicroscopicRightProfile k l p.1 ξ p.2 j) := by
  apply Measurable.of_eval
  intro i
  let e (u : P[k] → ℂ) := schurFlagTriangularEigenvector ξ u j
  let B (x : X[k,l]) := ginibreRingBlockRows (crossoverSpatialPhysicalAmplitudeFrame x) i
  have he : Continuous e := by
    let A (u : P[k] → ℂ) := schurFlagUpperOfSpectral ξ u - ξ j • (1:M[k])
    have hA : Continuous A :=
      (continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_id)).sub continuous_const
    exact continuous_pi fun r ↦ hA.matrix_adjugate.matrix_elem r j
  have hB : Measurable B :=
    (continuous_id.matrix_submatrix (Prod.mk i) id).measurable.comp measurable_crossoverSpatialPhysicalAmplitudeFrame
  let num (p : M[k] × (F[k] → ℂ)) := (l+1:ℝ)*(star p.2 ⬝ᵥ ((p.1ᴴ*p.1) *ᵥ p.2)).re
  let den (v : F[k] → ℂ) := ∑ a, ‖v a‖^2
  have hn : Continuous num := by
    unfold num
    change Continuous (fun p : M[k] × (F[k] → ℂ) ↦ (l+1:ℝ)*Complex.re
      (∑ a, star (p.2 a) * (((p.1ᴴ*p.1) *ᵥ p.2) a)))
    apply Continuous.const_mul
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ fun a _ ↦ by fun_prop
  have hd : Continuous den := continuous_finsetSum _ fun a _ ↦ (continuous_apply a).norm.pow 2
  let read (p : X[k,l] × (P[k] → ℂ)) := (B p.1,e p.2)
  have hRead : Measurable read := (hB.comp measurable_fst).prodMk (he.measurable.comp measurable_snd)
  change Measurable (fun p ↦ (num ∘ read) p/(den ∘ e ∘ Prod.snd) p)
  exact (hn.measurable.comp hRead).div (hd.measurable.comp (he.measurable.comp measurable_snd))

end NHBandPoisson
