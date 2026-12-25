module

public import NHBandPoisson.RingMassRatioBound

/-! Neighboring log-mass increments also bound the ring overlap from below. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem three_exp_neg_maxRingLogMassIncrement_mul_le_neighborhoodMass (v : BandVector W ℓ)
    (hv : ∀ b, 0<blockMass v b) (b : Fin ℓ) :
    3*Real.exp (-maxRingLogMassIncrement v)*blockMass v b≤neighborhoodMass v b := by
  let μ := blockMass v
  let x (k : Fin ℓ) := Real.log (μ k)
  let y := logMassIncrements x
  let M := ‖y‖
  have hM (k : Fin ℓ) : |y k|≤M := by
    have h := (pi_norm_le_iff_of_nonneg (x := y) (norm_nonneg y)).mp (le_rfl : ‖y‖≤‖y‖) k
    simpa only [Real.norm_eq_abs] using h
  have hRatio (j : Fin ℓ) (hj : -M≤x j-x b) : Real.exp (-M)*μ b≤μ j := by
    have h := Real.exp_le_exp.mpr hj
    unfold x at h
    rw [Real.exp_sub,Real.exp_log (hv _),Real.exp_log (hv _)] at h
    exact (le_div_iff₀ (hv b)).mp h
  have hplus : Real.exp (-M)*μ b≤μ (finRotate ℓ b) := by
    apply hRatio
    change -M≤y b
    exact (abs_le.mp (hM b)).1
  have hminus : Real.exp (-M)*μ b≤μ ((finRotate ℓ).symm b) := by
    apply hRatio
    have heq : x ((finRotate ℓ).symm b)-x b= -y ((finRotate ℓ).symm b) := by
      unfold y logMassIncrements
      rw [Equiv.apply_symm_apply]
      ring
    rw [heq]
    exact neg_le_neg (abs_le.mp (hM _)).2
  have hself : Real.exp (-M)*μ b≤μ b :=
    mul_le_of_le_one_left (hv b).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
  change 3*Real.exp (-M)*μ b≤μ ((finRotate ℓ).symm b)+μ b+μ (finRotate ℓ b)
  linarith only [hplus,hminus,hself]

theorem blockMass_le_neighborhoodMass (v : BandVector W ℓ) (b : Fin ℓ) :
    blockMass v b≤neighborhoodMass v b := by
  unfold neighborhoodMass
  have h (j : Fin ℓ) : 0≤blockMass v j := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  linarith only [h ((finRotate ℓ).symm b),h (finRotate ℓ b)]

theorem mul_inverseOverlapAdjugateNumerator_le_of_pinnedMassShare
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (S : BandMatrix W ℓ)
    (v : BandVector W ℓ) (a : Site W ℓ) (ha : v a=1) (hS : S *ᵥ v=0)
    {B : ℝ} (hB : ∀ i : Site W ℓ, 3*B*blockMass v i.1≤∑ j : AdjacentRowColumns R i, ‖v j.val‖^2) :
    B*inverseOverlapAdjugateNumerator S≤gammaAdjugateNumerator R S := by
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
    _ = (∑ i : Site W ℓ, (3*B*blockMass v i.1)*‖S.adjugate a i‖^2)/(3*(W:ℝ)) := by
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hB i) (sq_nonneg _))

end NHBandPoisson
