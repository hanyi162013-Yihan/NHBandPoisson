module

public import NHBandPoisson.PhaseProductMultiplier

/-! The fourth power bound follows by applying the phase multiplier
twice and recording the one-step increase in degree. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson

noncomputable def phasePrefixNormBound (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (v₀ : ℂ) (v : Fin n → ℂ) : ℝ :=
  ‖v₀‖+phaseRealInterpolationConstant D*
    Real.sqrt (3*(∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i)))

private def phasePrefixOutputExponents {n : ℕ} {I : Type*} (k : I → Fin n → ℕ)
    (r : (Unit ⊕ Fin n) × I) : Fin n → ℕ :=
  r.1.elim (fun _ ↦ k r.2) (phasePrefixRaise (k r.2))

private def phasePrefixOutputCoefficients {n : ℕ} {I : Type*} (v₀ : ℂ) (v : Fin n → ℂ)
    (c : I → ℂ) (r : (Unit ⊕ Fin n) × I) : ℂ :=
  r.1.elim (fun _ ↦ v₀) v*c r.2

private theorem phaseProductPolynomial_eq_mul_prefix {n : ℕ} {I : Type*} [Fintype I]
    (v₀ : ℂ) (v : Fin n → ℂ) (c : I → ℂ) (k : I → Fin n → ℕ) (x : Fin n → ℝ) :
    phaseProductPolynomial (phasePrefixOutputCoefficients v₀ v c) (phasePrefixOutputExponents k) x=
      phasePrefixMultiplier v₀ v x*phaseProductPolynomial c k x := by
  unfold phaseProductPolynomial phasePrefixMultiplier
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,add_mul,Finset.sum_mul,Finset.mul_sum]
  simp only [phasePrefixOutputCoefficients,phasePrefixOutputExponents,Sum.elim_inl,Sum.elim_inr,
    Finset.univ_unique,Finset.sum_singleton]
  congr 1
  · exact Finset.sum_congr rfl (fun r _ ↦ by ring)
  · exact Finset.sum_congr rfl (fun j _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ ↦ by rw [phaseMonomial_prefixRaise]; ring))

private theorem phasePrefixOutputExponents_pos_le {n : ℕ} {D : ℕ} {I : Type*}
    (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) (r : (Unit ⊕ Fin n) × I) (i : Fin n) :
    0<phasePrefixOutputExponents k r i ∧ phasePrefixOutputExponents k r i≤D+1 := by
  obtain ⟨j,r⟩ := r
  have h := hk r i
  cases j with
  | inl j => exact ⟨h.1,h.2.trans (Nat.le_succ _)⟩
  | inr j =>
    change 0<phasePrefixRaise (k r) j i ∧ phasePrefixRaise (k r) j i≤D+1
    unfold phasePrefixRaise
    split <;> omega

theorem phaseProductL2Norm_prefixMultiplier_sq_le (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseProductL2Norm a (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductPolynomial c k x)≤
      phasePrefixNormBound (D+1) a v₀ v*phasePrefixNormBound D a v₀ v*
        phaseProductL2Norm a (phaseProductPolynomial c k) := by
  have h₁ := phaseProductL2Norm_prefixMultiplier_le D a ha v₀ v c k hk
  have h₂ := phaseProductL2Norm_prefixMultiplier_le (D+1) a ha v₀ v
    (phasePrefixOutputCoefficients v₀ v c) (phasePrefixOutputExponents k)
    (phasePrefixOutputExponents_pos_le k hk)
  have hPrefix :
      phaseProductPolynomial (phasePrefixOutputCoefficients v₀ v c) (phasePrefixOutputExponents k)=
        fun x ↦ phasePrefixMultiplier v₀ v x*phaseProductPolynomial c k x :=
    funext (phaseProductPolynomial_eq_mul_prefix v₀ v c k)
  rw [hPrefix] at h₂
  have hI :
      (fun x ↦ phasePrefixMultiplier v₀ v x*
        (phasePrefixMultiplier v₀ v x*phaseProductPolynomial c k x))=
      (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductPolynomial c k x) := by
    funext x
    ring
  rw [hI] at h₂
  have hN : 0≤phasePrefixNormBound (D+1) a v₀ v := by
    unfold phasePrefixNormBound phaseRealInterpolationConstant
    positivity
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ hN).trans_eq (mul_assoc _ _ _).symm)

noncomputable def phaseMultiplierWeightedSquare (r : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (v₀ : ℂ) (v : Fin n → ℂ) : ℝ :=
  ‖v₀‖^2+∑ i, (1+a i)^r*‖v i‖^2

noncomputable def phaseMultiplierConstant (D : ℕ) : ℝ :=
  1+phaseRealInterpolationConstant D*
    Real.sqrt (3*((phaseInterpolationConstant D)^2*(2*Real.pi*Real.exp 1)))

theorem phaseMultiplierWeightedSquare_nonneg (r : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) :
    0≤phaseMultiplierWeightedSquare r a v₀ v := by
  unfold phaseMultiplierWeightedSquare
  exact add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (by linarith [ha i]) _) (sq_nonneg _)))

theorem phasePrefixNormBound_le_weightedSquare (D r : ℕ) (hr : 2*D+1≤r)
    {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) :
    phasePrefixNormBound D a v₀ v≤
      phaseMultiplierConstant D * Real.sqrt (phaseMultiplierWeightedSquare r a v₀ v) := by
  let C := (phaseInterpolationConstant D)^2*(2*Real.pi*Real.exp 1)
  let S := phaseMultiplierWeightedSquare r a v₀ v
  let V := ∑ i, (1+a i)^r*‖v i‖^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hS : 0≤S := phaseMultiplierWeightedSquare_nonneg r a ha v₀ v
  have hV : 0≤V :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (by linarith [ha i]) _) (sq_nonneg _))
  have hv : ‖v₀‖≤Real.sqrt S := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS]
    exact le_add_of_nonneg_right hV
  have hLe : (∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i))≤C*S := by
    calc
      _ ≤ ∑ i, C*((1+a i)^r*‖v i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (1+a i)^(2*D+1)≤(1+a i)^r :=
          pow_le_pow_right₀ (by linarith [ha i]) hr
        unfold phaseDilationSquareBound
        rw [show ‖v i‖^2*(C*(1+a i)^(2*D+1))=C*((1+a i)^(2*D+1)*‖v i‖^2) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) hC
      _ = C*V := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC
  have hQ : Real.sqrt (3*(∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i)))≤
      Real.sqrt (3*C)*Real.sqrt S := by
    rw [← Real.sqrt_mul (by positivity : 0≤3*C),mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLe (by norm_num))
  unfold phasePrefixNormBound phaseMultiplierConstant
  change ‖v₀‖+phaseRealInterpolationConstant D*Real.sqrt _≤
    (1+phaseRealInterpolationConstant D*Real.sqrt (3*C))*Real.sqrt S
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add hv (mul_le_mul_of_nonneg_left hQ (by unfold phaseRealInterpolationConstant; positivity))

theorem phaseProductL2Norm_prefixMultiplier_fourth_bound (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseProductL2Norm a (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductPolynomial c k x)≤
      (phaseMultiplierConstant (D+1)*phaseMultiplierConstant D)*
        phaseMultiplierWeightedSquare (2*D+3) a v₀ v *
        phaseProductL2Norm a (phaseProductPolynomial c k) := by
  let S := phaseMultiplierWeightedSquare (2*D+3) a v₀ v
  have hS : 0≤S := phaseMultiplierWeightedSquare_nonneg _ a ha v₀ v
  have hA := phasePrefixNormBound_le_weightedSquare (D+1) (2*D+3) (by omega) a ha v₀ v
  have hB := phasePrefixNormBound_le_weightedSquare D (2*D+3) (by omega) a ha v₀ v
  have hB₀ : 0≤phasePrefixNormBound D a v₀ v := by
    unfold phasePrefixNormBound phaseRealInterpolationConstant
    positivity
  have hA₀ : 0≤phaseMultiplierConstant (D+1)*Real.sqrt S := by
    unfold phaseMultiplierConstant phaseRealInterpolationConstant
    positivity
  refine (phaseProductL2Norm_prefixMultiplier_sq_le D a ha v₀ v c k hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (mul_le_mul hA hB hB₀ hA₀).trans_eq ?_
  change (phaseMultiplierConstant (D+1)*Real.sqrt S)*(phaseMultiplierConstant D*Real.sqrt S)=_
  rw [show (phaseMultiplierConstant (D+1)*Real.sqrt S)*(phaseMultiplierConstant D*Real.sqrt S)=
    (phaseMultiplierConstant (D+1)*phaseMultiplierConstant D)*(Real.sqrt S)^2 by ring,
    Real.sq_sqrt hS]

end NHBandPoisson
