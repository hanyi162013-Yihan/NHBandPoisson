module

public import NHBandPoisson.CrossoverSourcePositiveDefectCubicQuartic

/-! The retained volume bound continues to hold after adding the
quartic loss from the translated source and the exact linear Haar term. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "J[" k "," n "]" => (Fin n × K[k])
local notation "V[" k "," n "]" => EuclideanSpace ℝ J[k,n]

set_option maxHeartbeats 14500000 in
theorem exists_lintegral_crossoverSourcePositiveRetainedQuartic_le (k : ℕ) {δ c T : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) (hc : 0<c) (hc' : c≤1) (hT : 0≤T) :
    ∃ r C W₀ : ℝ, 0<r ∧ 0<C ∧ 0<W₀ ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i,e.symm i≠i) →
      ∀ {q W ε : ℝ}, 0≤q → q≤1-δ → W₀≤W → 0<ε → ε≤r →
      ∀ (D I : Finset (Fin n)),
      let A := crossoverPositiveDefectPrecision k q c D
      let F := ginibreAdjacentSumOn I e (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
      let Q := crossoverSourcePositiveDefectClippedQuartic ε
      let H (x : J[k,n] → ℝ) := ∑ i ∈ Dᶜ, ∑ p, crossoverPositiveDefectHaarCharacter k p*x (i,p)
      (∫⁻ x : J[k,n] → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+H x-W*F (toLp 2 x)+T*W*Q (toLp 2 x)))) ≤
        ENNReal.ofReal (Real.exp (C*((n:ℝ)/W+(n:ℝ)/Real.sqrt W)))*
          ∫⁻ x : J[k,n] → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x))) := by
  let a := min (δ/9) c
  have ha : 0<a := lt_min (by positivity) hc
  let B := 1+∑ p : K[k], |crossoverPositiveDefectHaarCharacter k p|
  have hB : 0<B := by unfold B; positivity
  let W₀ := (max (4*B) (2/a))^2
  have hM : 0<max (4*B) (2/a) := (by positivity : 0<4*B).trans_le (le_max_left _ _)
  have hW₀ : 0<W₀ := sq_pos_of_pos hM
  obtain ⟨r,C₀,hr,hC₀,hTilt⟩ := exists_integral_exp_crossoverSourcePositiveDefectCubicQuartic_le k hδ hδ' hc hc'
    (B := 2*(T+1)) (by positivity)
  let C₁ := ((2*B)^2/2+a⁻¹)*(Fintype.card K[k]:ℝ)/2
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  let C := C₀+C₁
  refine ⟨r,C,W₀,hr,add_pos_of_pos_of_nonneg hC₀ hC₁,hW₀,?_⟩
  intro n e he q W ε hq hBulk hWidth hε hCut D I A F Q H
  have hW : 0<W := hW₀.trans_le hWidth
  have hRoot : max (4*B) (2/a)≤Real.sqrt W := by
    have h := Real.sqrt_le_sqrt hWidth
    simpa only [W₀,Real.sqrt_sq hM.le] using h
  have hBa : 4*B≤Real.sqrt W := (le_max_left _ _).trans hRoot
  have hAa : 2≤a*Real.sqrt W := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hRoot)
  have hP := posDef_crossoverPositiveDefectPrecision k hq hδ hδ' hBulk hc hc' D
  let μ := multivariateGaussian (0:V[k,n]) ((2*W)⁻¹ • A⁻¹)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_crossoverPositivePairCoordinateRemainder q).comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  let G (z : V[k,n]) := ENNReal.ofReal (Real.exp (-W*F z+T*W*Q z))
  have hG : Measurable G := (((hF.const_mul _).add
    ((continuous_crossoverSourcePositiveDefectClippedQuartic ε).measurable.const_mul _)).exp).ennreal_ofReal
  have hMom := hTilt e he hq hBulk hW hε hCut (s := -2) (t := 2*T)
    (by rw [abs_neg,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]; linarith only [hT]) (by positivity) (by linarith) D I
  have hSq (x : V[k,n]) : G x^2=ENNReal.ofReal (Real.exp (((-2:ℝ)*W)*F x+(2*T)*W*Q x)) := by
    unfold G
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hG₂ : (∫⁻ z, G z^2 ∂μ) ≤ ENNReal.ofReal (Real.exp (C₀*(n:ℝ)/W)) := by
    simp_rw [hSq]
    exact (ofReal_integral_eq_lintegral_ofReal hMom.1
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)) ▸ ENNReal.ofReal_le_ofReal hMom.2
  have hZ := lintegral_crossoverGaussianLinear_and_test_le hP hW ha
    (crossoverPositiveDefectPrecision_lower k hq hδ hδ' hBulk hc' D) hBa hAa G hG _ hG₂
  have hH (x : J[k,n] → ℝ) : H x≤∑ j : J[k,n], (B*|x j|+B*(x j)^2) := by
    have hC (p : K[k]) : |crossoverPositiveDefectHaarCharacter k p|≤B :=
      (Finset.single_le_sum (fun a _ ↦ abs_nonneg (crossoverPositiveDefectHaarCharacter k a))
        (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
    have hTerm (i : Fin n) (p : K[k]) : crossoverPositiveDefectHaarCharacter k p*x (i,p)≤B*|x (i,p)|+B*(x (i,p))^2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hC p) (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    unfold H
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ hTerm i p).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity))
  refine (lintegral_mono (g := fun x : J[k,n] → ℝ ↦ G (toLp 2 x)*ENNReal.ofReal
    (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))) fun x ↦ ?_).trans (hZ.trans ?_)
  · change _ ≤ ENNReal.ofReal (Real.exp (-W*F (toLp 2 x)+T*W*Q (toLp 2 x)))*
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+∑ j, (B*|x j|+B*(x j)^2)))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hH x]))
  · rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have heq : ((2*B)^2/2+a⁻¹)*((n:ℝ)*Fintype.card K[k])/(2*Real.sqrt W) = C₁*((n:ℝ)/Real.sqrt W) := by
      unfold C₁
      field_simp [Real.sqrt_ne_zero'.mpr hW]
    rw [heq,mul_div_assoc C₀]
    have h₁ : 0≤(n:ℝ)/W := by positivity
    have h₂ : 0≤(n:ℝ)/Real.sqrt W := by positivity
    dsimp only [C]
    nlinarith only [mul_nonneg hC₀.le h₁,mul_nonneg hC₀.le h₂,mul_nonneg hC₁ h₁]

end NHBandPoisson
