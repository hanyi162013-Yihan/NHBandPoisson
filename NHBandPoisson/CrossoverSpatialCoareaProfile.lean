module

public import NHBandPoisson.CrossoverSpatialFinitePinCoordinates

/-! Joint measurability of the right profile used by marked coarea. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l m W : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "R" => F ⊕ Fin m
local notation "M" => Matrix F F ℂ
local notation "Z" => F → ℂ
local notation "P" => FlagLowerEntry (k+1) → ℂ

theorem continuous_schurFlagTriangularEigenvector_joint (j : F) :
    Continuous (fun p : Z × P ↦ schurFlagTriangularEigenvector p.1 p.2 j) := by
  let A (p : Z × P) := schurFlagUpperOfSpectral p.1 p.2-p.1 j • (1:M)
  have hA : Continuous A :=
    continuous_schurFlagUpperOfSpectral.sub (((continuous_apply j).comp continuous_fst).smul continuous_const)
  exact continuous_pi fun i ↦ hA.matrix_adjugate.matrix_elem i j

set_option maxHeartbeats 3800000 in
theorem measurable_crossoverSpatialCanonicalGramRightProfile_joint :
    Measurable (fun p : (J → M) × (Z × P) ↦ crossoverSpatialCanonicalGramRightProfile p.1 p.2.1 p.2.2) := by
  let T := (J → M) × (Z × P)
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  let e (p : T) := schurFlagTriangularEigenvector p.2.1 p.2.2 j
  let B (p : T) := p.1 i
  have he : Measurable e := (continuous_schurFlagTriangularEigenvector_joint j).measurable.comp measurable_snd
  have hB : Measurable B := (measurable_pi_apply i).comp measurable_fst
  let num (p : M × Z) := (l+1:ℝ)*(star p.2 ⬝ᵥ (p.1 *ᵥ p.2)).re
  let den (v : Z) := ∑ b, ‖v b‖^2
  have hn : Continuous num := by
    unfold num
    change Continuous (fun p : M × Z ↦ (l+1:ℝ)*Complex.re (∑ b, star (p.2 b)*(p.1 *ᵥ p.2) b))
    apply Continuous.const_mul
    apply Complex.continuous_re.comp
    exact continuous_finsetSum _ fun a _ ↦ by fun_prop
  have hd : Continuous den := continuous_finsetSum _ fun a _ ↦ (continuous_apply a).norm.pow 2
  change Measurable (fun p : T ↦ num (B p,e p)/den (e p))
  exact (hn.measurable.comp (hB.prodMk he)).div (hd.measurable.comp he)

theorem schurFlagRightBlockMassProfile_eq_canonicalGram (d : R ≃ Site W (l+1))
    (u : ComplexUnitary R) (ξ : Z) (v : P) :
    schurFlagRightBlockMassProfile d u ξ v =
      crossoverSpatialCanonicalGramRightProfile
        (fun i ↦ schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i) ξ v := by
  funext j i
  rw [schurFlagRightBlockMassProfile_eq_gram_quadratic]
  simp only [crossoverSpatialCanonicalGramRightProfile,Nat.cast_succ]

set_option maxHeartbeats 3600000 in
theorem measurable_schurFlagRightBlockMassProfile_joint (d : R ≃ Site W (l+1)) :
    Measurable (fun p : ComplexUnitary R × (Z × P) ↦ schurFlagRightBlockMassProfile d p.1 p.2.1 p.2.2) := by
  let f (p : (J → M) × (Z × P)) := crossoverSpatialCanonicalGramRightProfile p.1 p.2.1 p.2.2
  let G (u : ComplexUnitary R) (i : J) := schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i
  have hG : Measurable G := (measurable_schurFlagRingBlockMass_field d).comp
    (continuous_subtype_val.matrix_submatrix id Sum.inl).measurable
  have hf : Measurable f := measurable_crossoverSpatialCanonicalGramRightProfile_joint
  let read := Prod.map G (id : Z × P → Z × P)
  have hr : Measurable read := hG.prodMap measurable_id
  have hEq : (fun p : ComplexUnitary R × (Z × P) ↦ schurFlagRightBlockMassProfile d p.1 p.2.1 p.2.2) =
      f ∘ read := funext fun p ↦ schurFlagRightBlockMassProfile_eq_canonicalGram d p.1 p.2.1 p.2.2
  rw [hEq]
  exact hf.comp hr

end NHBandPoisson
