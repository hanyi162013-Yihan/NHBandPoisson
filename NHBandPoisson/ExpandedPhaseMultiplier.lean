module

public import NHBandPoisson.ExpandedPhaseTensor
public import NHBandPoisson.TiltedCirclePrefixMultiplier

/-! Lemma 8.1, Step 4. The second multiplication increases the degree by
one. We track the resulting weight through translations of Fourier
support and rotations of the independent phases. -/

@[expose] public section

open MeasureTheory

namespace NHBandPoisson.ExpandedPhase

noncomputable def prefixNormBound (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (v₀ : ℂ) (v : Fin n → ℂ) : ℝ :=
  ‖v₀‖+phaseRealInterpolationConstant D*
    Real.sqrt (3*(∑ i, ‖v i‖^2*dilationBound D (a i)))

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
      prefixNormBound (D+1) a v₀ v*prefixNormBound D a v₀ v*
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
  have hN : 0≤prefixNormBound (D+1) a v₀ v := by
    unfold prefixNormBound phaseRealInterpolationConstant
    positivity
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ hN).trans_eq (mul_assoc _ _ _).symm)

noncomputable def multiplierConstant (D : ℕ) : ℝ :=
  1+phaseRealInterpolationConstant D*
    Real.sqrt (3*((phaseInterpolationConstant D)^2*massConstant))

theorem prefixNormBound_le_weightedSquare (D r : ℕ) (hr : D≤r)
    {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) :
    prefixNormBound D a v₀ v≤
      multiplierConstant D * Real.sqrt (phaseMultiplierWeightedSquare r a v₀ v) := by
  let C := (phaseInterpolationConstant D)^2*massConstant
  let S := phaseMultiplierWeightedSquare r a v₀ v
  let V := ∑ i, (1+a i)^r*‖v i‖^2
  have hC : 0≤C := by dsimp [C,massConstant]; positivity
  have hS : 0≤S := phaseMultiplierWeightedSquare_nonneg r a ha v₀ v
  have hV : 0≤V :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (by linarith [ha i]) _) (sq_nonneg _))
  have hv : ‖v₀‖≤Real.sqrt S := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS]
    exact le_add_of_nonneg_right hV
  have hLe : (∑ i, ‖v i‖^2*dilationBound D (a i))≤C*S := by
    calc
      _ ≤ ∑ i, C*((1+a i)^r*‖v i‖^2) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (1+a i)^D≤(1+a i)^r :=
          pow_le_pow_right₀ (by linarith [ha i]) hr
        unfold dilationBound
        rw [show ‖v i‖^2*(C*(1+a i)^D)=C*((1+a i)^D*‖v i‖^2) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (sq_nonneg _)) hC
      _ = C*V := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC
  have hQ : Real.sqrt (3*(∑ i, ‖v i‖^2*dilationBound D (a i)))≤
      Real.sqrt (3*C)*Real.sqrt S := by
    rw [← Real.sqrt_mul (by positivity : 0≤3*C),mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLe (by norm_num))
  unfold prefixNormBound multiplierConstant
  change ‖v₀‖+phaseRealInterpolationConstant D*Real.sqrt _≤
    (1+phaseRealInterpolationConstant D*Real.sqrt (3*C))*Real.sqrt S
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add hv (mul_le_mul_of_nonneg_left hQ (by unfold phaseRealInterpolationConstant; positivity))

theorem phaseProductL2Norm_prefixMultiplier_fourth_bound (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseProductL2Norm a (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductPolynomial c k x)≤
      (multiplierConstant (D+1)*multiplierConstant D)*
        phaseMultiplierWeightedSquare (D+1) a v₀ v *
        phaseProductL2Norm a (phaseProductPolynomial c k) := by
  let S := phaseMultiplierWeightedSquare (D+1) a v₀ v
  have hS : 0≤S := phaseMultiplierWeightedSquare_nonneg _ a ha v₀ v
  have hA := prefixNormBound_le_weightedSquare (D+1) (D+1) (by omega) a ha v₀ v
  have hB := prefixNormBound_le_weightedSquare D (D+1) (by omega) a ha v₀ v
  have hB₀ : 0≤prefixNormBound D a v₀ v := by
    unfold prefixNormBound phaseRealInterpolationConstant
    positivity
  have hA₀ : 0≤multiplierConstant (D+1)*Real.sqrt S := by
    unfold multiplierConstant phaseRealInterpolationConstant
    positivity
  refine (phaseProductL2Norm_prefixMultiplier_sq_le D a ha v₀ v c k hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (mul_le_mul hA hB hB₀ hA₀).trans_eq ?_
  change (multiplierConstant (D+1)*Real.sqrt S)*(multiplierConstant D*Real.sqrt S)=_
  rw [show (multiplierConstant (D+1)*Real.sqrt S)*(multiplierConstant D*Real.sqrt S)=
    (multiplierConstant (D+1)*multiplierConstant D)*(Real.sqrt S)^2 by ring,
    Real.sq_sqrt hS]

theorem phaseProductL2Norm_laurentPrefixMultiplier_fourth (d : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ)
    (hb : ∀ r i, b i≤k r i ∧ k r i≤b i+d) :
    phaseProductL2Norm a (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*phaseProductLaurentPolynomial c k x)≤
      (multiplierConstant (d+2)*multiplierConstant (d+1))*
        phaseMultiplierWeightedSquare (d+2) a v₀ v *
        phaseProductL2Norm a (phaseProductLaurentPolynomial c k) := by
  let e (r : I) (i : Fin n) := (k r i-b i+1).toNat
  let q (i : Fin n) := b i-1
  let P := phaseProductPolynomial c e
  have he (r : I) (i : Fin n) : 0<e r i ∧ e r i≤d+1 := by
    dsimp [e]
    have h₁ := (hb r i).1
    have h₂ := (hb r i).2
    omega
  have hP : phaseProductLaurentPolynomial c k=fun x ↦ phaseLaurentMonomial q x*P x :=
    funext (phaseProductLaurentPolynomial_eq_shift c k b (fun r i ↦ (hb r i).1))
  rw [hP,phaseProductL2Norm_mul_phaseLaurentMonomial]
  have hF :
      (fun x ↦ (phasePrefixMultiplier v₀ v x)^2*(phaseLaurentMonomial q x*P x))=
      (fun x ↦ phaseLaurentMonomial q x*((phasePrefixMultiplier v₀ v x)^2*P x)) := by
    funext x
    ring
  rw [hF,phaseProductL2Norm_mul_phaseLaurentMonomial]
  exact phaseProductL2Norm_prefixMultiplier_fourth_bound (d+1) a ha v₀ v c e he

/-- The fourth-moment prefix estimate of Lemma 8.1 for a Laurent polynomial
whose exponents lie in a translate of a cube of side length `d`. -/
theorem phaseCircleL2Norm_prefixMultiplier_fourth (d : ℕ) {n : ℕ} (ξ : Fin n → ℂ)
    (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℤ) (b : Fin n → ℤ)
    (hb : ∀ r i, b i≤k r i ∧ k r i≤b i+d) :
    phaseCircleL2Norm ξ (fun θ ↦ (phaseCirclePrefixMultiplier v₀ v θ)^2*
      phaseCircleLaurentPolynomial c k θ)≤
      (multiplierConstant (d+2)*multiplierConstant (d+1))*
        phaseMultiplierWeightedSquare (d+2) (fun i ↦ ‖ξ i‖) v₀ v*
        phaseCircleL2Norm ξ (phaseCircleLaurentPolynomial c k) := by
  let v' (i : Fin n) := v i*phaseTiltPrefixRotation ξ i
  let c' (r : I) := c r*phaseTiltLaurentRotation ξ (k r)
  have hP := phaseCircleL2Norm_eq_centered ξ (continuous_phaseCircleLaurentPolynomial c k)
    (phaseCircleLaurentPolynomial_comp_tilt ξ c k)
  have hC : Continuous (fun θ ↦ (phaseCirclePrefixMultiplier v₀ v θ)^2*phaseCircleLaurentPolynomial c k θ) :=
    ((continuous_phaseCirclePrefixMultiplier v₀ v).pow 2).mul (continuous_phaseCircleLaurentPolynomial c k)
  have hF : ∀ x : Fin n → ℝ,
      (phaseCirclePrefixMultiplier v₀ v (fun i ↦ phaseTiltCoordinate (ξ i) (x i)))^2*
        phaseCircleLaurentPolynomial c k (fun i ↦ phaseTiltCoordinate (ξ i) (x i))=
        (phasePrefixMultiplier v₀ v' x)^2*phaseProductLaurentPolynomial c' k x := by
    intro x
    rw [phaseCirclePrefixMultiplier_comp_tilt ξ,phaseCircleLaurentPolynomial_comp_tilt ξ]
  rw [phaseCircleL2Norm_eq_centered ξ hC hF,hP]
  have hW : phaseMultiplierWeightedSquare (d+2) (fun i ↦ ‖ξ i‖) v₀ v' =
      phaseMultiplierWeightedSquare (d+2) (fun i ↦ ‖ξ i‖) v₀ v := by
    simp only [phaseMultiplierWeightedSquare,v',norm_mul,norm_phaseTiltPrefixRotation,mul_one]
  rw [← hW]
  exact phaseProductL2Norm_laurentPrefixMultiplier_fourth d _ (fun i ↦ norm_nonneg (ξ i)) v₀ v' c' k b hb

end NHBandPoisson.ExpandedPhase
