module

public import NHBandPoisson.ConditionalInverseOverlap
public import NHBandPoisson.PinnedSpectralWeight

/-! Compare the adjacency-weighted spectral mark with the
diagonal-block overlap using the right block masses on the fiber. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def gammaAdjugateNumerator (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (S : BandMatrix W ℓ) : ℝ :=
  (∑ i : Site W ℓ, ∑ j : AdjacentRowColumns R i, ‖S.adjugate j.val i‖^2)/(3*(W:ℝ))

theorem continuous_gammaAdjugateNumerator (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] :
    Continuous (gammaAdjugateNumerator (W := W) R) := by
  unfold gammaAdjugateNumerator
  have hA : Continuous (fun S : BandMatrix W ℓ ↦ S.adjugate) := continuous_id.matrix_adjugate
  have h (i : Site W ℓ) (j : AdjacentRowColumns R i) :
      Continuous (fun S : BandMatrix W ℓ ↦ ‖S.adjugate j.val i‖^2) :=
    ((hA.matrix_elem j.val i).norm).pow 2
  exact (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦ h i j))).div_const _

theorem gammaAdjugateNumerator_nonneg (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (S : BandMatrix W ℓ) :
    0 ≤ gammaAdjugateNumerator R S := by
  unfold gammaAdjugateNumerator
  positivity

theorem gammaAdjugateNumerator_le_of_pinnedMassShare (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (S : BandMatrix W ℓ) (v : BandVector W ℓ) (a : Site W ℓ) (ha : v a=1) (hS : S *ᵥ v=0)
    {B : ℝ} (hB : ∀ i : Site W ℓ, (∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)≤3*B*blockMass v i.1) :
    gammaAdjugateNumerator R S ≤ B*inverseOverlapAdjugateNumerator S := by
  have hAdj (i j : Site W ℓ) : ‖S.adjugate j i‖^2=‖v j‖^2*‖S.adjugate a i‖^2 := by
    rw [adjugate_apply_eq_pinned_outer S v a hS ha,norm_mul,mul_pow]
  have hN : inverseOverlapAdjugateNumerator S=∑ i : Site W ℓ, (blockMass v i.1/(W:ℝ))*‖S.adjugate a i‖^2 := by
    unfold inverseOverlapAdjugateNumerator
    have hSum : (∑ b : Fin ℓ, ∑ r : Fin W, ∑ c : Fin W, ‖S.adjugate (b,r) (b,c)‖^2)=
        ∑ b : Fin ℓ, ∑ r : Fin W, ∑ c : Fin W, ‖v (b,r)‖^2*‖S.adjugate a (b,c)‖^2 := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_congr rfl (fun c _ ↦ hAdj (b,c) (b,r))
    rw [hSum,Fintype.sum_prod_type,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,Finset.sum_div]
    unfold blockMass
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold gammaAdjugateNumerator
  have hSum : (∑ i : Site W ℓ, ∑ j : AdjacentRowColumns R i, ‖S.adjugate j.val i‖^2)=
      ∑ i : Site W ℓ, (∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)*‖S.adjugate a i‖^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ hAdj i j.val)
  rw [hSum,hN]
  calc
    _ ≤ (∑ i : Site W ℓ, (3*B*blockMass v i.1)*‖S.adjugate a i‖^2)/(3*(W:ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _))
    _ = _ := by
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem gammaAdjugateNumerator_le_of_massShare (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (S : BandMatrix W ℓ) (v : BandVector W ℓ) (a : Site W ℓ) (ha : v a≠0) (hS : S *ᵥ v=0)
    {B : ℝ} (hB : ∀ i : Site W ℓ, (∑ j : AdjacentRowColumns R i, ‖v j.val‖^2)≤3*B*blockMass v i.1) :
    gammaAdjugateNumerator R S ≤ B*inverseOverlapAdjugateNumerator S := by
  let c := (v a)⁻¹
  let u := c • v
  have hu : u a=1 := inv_mul_cancel₀ ha
  have hS' : S *ᵥ u=0 := by unfold u; rw [Matrix.mulVec_smul,hS,smul_zero]
  apply gammaAdjugateNumerator_le_of_pinnedMassShare R S u a hu hS'
  intro i
  unfold u blockMass at *
  simp_rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← Finset.mul_sum]
  rw [show (3*B)*(‖c‖^2*∑ j : Fin W, ‖v (i.1,j)‖^2)=
    ‖c‖^2*((3*B)*∑ j : Fin W, ‖v (i.1,j)‖^2) by ring]
  exact mul_le_mul_of_nonneg_left (hB i) (sq_nonneg _)

end NHBandPoisson
