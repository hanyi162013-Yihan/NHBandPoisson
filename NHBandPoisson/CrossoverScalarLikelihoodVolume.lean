module

public import NHBandPoisson.CrossoverScalarMaskedTilt
public import NHBandPoisson.CrossoverScalarWeightedGaussian
public import NHBandPoisson.QuadraticFormInverseLower

/-! The linear determinant weight and the nonlinear action on the
unaffected edges share a single normalized scalar Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

theorem measurable_crossoverPositiveScalarRemainder (q : ℝ) :
    Measurable (crossoverPositiveScalarRemainder q) := by
  unfold crossoverPositiveScalarRemainder crossoverScalarFrameStepEnergy localEnergy ratioEnergy
    neighborhoodRatio crossoverScalarActionQuadratic
  fun_prop

theorem measurable_crossoverCompactScalarRemainder (q : ℝ) :
    Measurable (crossoverCompactScalarRemainder q) := by
  let P (x : E) := (EuclideanSpace.proj (𝕜 := ℝ) ((1 : Fin 2), ())) x
  let Q (x : E) := (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 2), ())) x
  let T (x : E) := crossoverRankOneAngularFactor (P x) (Q x)
  have hP : Measurable P := (EuclideanSpace.proj _).continuous.measurable
  have hQ : Measurable Q := (EuclideanSpace.proj _).continuous.measurable
  have hT : Measurable T := by
    unfold T crossoverRankOneAngularFactor
    have hp := Complex.ofRealCLM.continuous.measurable.comp hP
    have hq := Complex.ofRealCLM.continuous.measurable.comp hQ
    exact (((Complex.continuous_exp.measurable.comp (hp.mul_const Complex.I)).add measurable_const).add
      (Complex.continuous_exp.measurable.comp (hq.neg.mul_const Complex.I))).div_const _
  have hR : Measurable (fun x ↦ crossoverScalarActionQuadratic q (P x) (Q x)) := by
    unfold crossoverScalarActionQuadratic
    fun_prop
  exact (Complex.continuous_re.measurable.comp
    ((Complex.measurable_log.comp hT).add ((hT.inv.sub measurable_const).const_mul (q:ℂ)))).add hR

/-- Both scalar likelihoods on the regular edges have their Gaussian
volume times an exponential of order L/W + L/√W. -/
theorem exists_crossoverCompletedScalarLikelihoodVolume_bounds {δ c P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (hP : 0 < P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin n)), (∀ i,e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin n)) (s : ℝ), |s| ≤ P*W →
        let A := (crossoverDefectPrecision q c D).submatrix (Prod.fst : Fin n × Unit → Fin n) Prod.fst
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
        let Z := ∫⁻ x : Fin n × Unit → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))
        let U := ENNReal.ofReal (Real.exp (C*((n:ℝ)/W+(n:ℝ)/Real.sqrt W)))*Z
        ∀ F : EuclideanSpace ℝ (Fin n × Unit) → ℝ, (F = F₀ ∨ F = F₁) →
          (∫⁻ x : Fin n × Unit → ℝ, ENNReal.ofReal (Real.exp
            (-W*(x ⬝ᵥ A *ᵥ x) + (∑ i, (B*|x i|+B*(x i)^2)) + s*F (toLp 2 x)))) ≤ U := by
  obtain ⟨r,C₀,hr,hC₀,H⟩ := exists_crossoverMaskedScalarTilt_bounds hδ hδ₁ hc hc₁
    (show 0 < 2*P by positivity)
  let a := min (δ/9) c
  have ha : 0 < a := lt_min (by positivity) hc
  let C₁ := ((2*B)^2/2+a⁻¹)/2
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  let C := C₀+C₁
  refine ⟨r,C,hr,add_pos_of_pos_of_nonneg hC₀ hC₁,?_⟩
  intro n e he q W ε hq hBulk hW hB hWidth hε hCut D I s hs A F₀ F₁ Z U F hF
  let J := Fin n × Unit
  let p : J ≃ Fin n := Equiv.prodUnique _ Unit
  let M := crossoverDefectPrecision q c D
  have hA : A.PosDef := (posDef_crossoverDefectPrecision hq hδ hδ₁ hBulk hc hc₁ D).submatrix p.injective
  have hLower : ∀ x : J → ℝ, a * (∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x :=
    submatrix_quadratic_ge_of_quadratic_ge
      (fun x ↦ (crossoverDefectPrecision_form_bounds hq hδ hδ₁ hBulk hc₁ D x).1) p.injective
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ J) ((2*W)⁻¹ • A⁻¹)
  have hCov : ((2*W)⁻¹ • (crossoverDefectPrecision q c D - (0:ℝ) • 1)⁻¹).submatrix
      (Prod.fst : J → Fin n) Prod.fst = (2*W)⁻¹ • A⁻¹ := by
    change ((2*W)⁻¹ • (M - (0:ℝ) • 1)⁻¹).submatrix p p =
      (2*W)⁻¹ • (M.submatrix p p)⁻¹
    rw [zero_smul, sub_zero, Matrix.inv_submatrix_equiv]
    rfl
  have hs₂ : |2*s| ≤ (2*P)*W := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hTilt := H e he hq hBulk hW (d := 0) (by positivity : 0 ≤ min (δ/9) c/2)
    hε hCut D I (2*s) hs₂
  dsimp only at hTilt
  rw [hCov] at hTilt
  have hMoment : Integrable (fun x ↦ Real.exp (2*s*F x)) μ ∧
      (∫ x, Real.exp (2*s*F x) ∂μ) ≤ Real.exp (C₀*(n:ℝ)/W) := by
    rcases hF with rfl | rfl
    · exact hTilt.1
    · exact hTilt.2
  have hMeas (f : E → ℝ) (hf : Measurable f) :
      Measurable (ginibreAdjacentSumOn I e (f ∘ ginibreEuclideanClip ε)) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hf.comp
      ((contDiff_ginibreEuclideanClip ε).continuous.measurable.comp
        (ginibreAdjacentCoordinateMap e i).continuous.measurable)
  have hm : Measurable F := by
    rcases hF with rfl | rfl
    · exact hMeas _ (measurable_crossoverPositiveScalarRemainder q)
    · exact hMeas _ (measurable_crossoverCompactScalarRemainder q)
  let G (x : EuclideanSpace ℝ J) := ENNReal.ofReal (Real.exp (s*F x))
  have hG : Measurable G := (Real.continuous_exp.measurable.comp (hm.const_mul s)).ennreal_ofReal
  have hG₂ : (∫⁻ x, G x^2 ∂μ) ≤ ENNReal.ofReal (Real.exp (C₀*(n:ℝ)/W)) := by
    have hSq (x : EuclideanSpace ℝ J) :
        G x ^ 2 = ENNReal.ofReal (Real.exp (2*s*F x)) := by
      unfold G
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    simp_rw [hSq]
    rw [← ofReal_integral_eq_lintegral_ofReal hMoment.1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hMoment.2
  have hI := lintegral_crossoverGaussianLinear_and_test_le hA hW ha hLower hB hWidth G hG _ hG₂
  have heq (x : J → ℝ) :
      ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+(∑ i,(B*|x i|+B*(x i)^2))+s*F (toLp 2 x))) =
        G (toLp 2 x) * ENNReal.ofReal
          (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)+(∑ i,(B*|x i|+B*(x i)^2)))) := by
    unfold G
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  refine (lintegral_congr heq).trans_le (hI.trans ?_)
  change _ ≤ U
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fintype.card_prod,
    Fintype.card_unit, mul_one, Fintype.card_fin]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hEx : ((2*B)^2/2+a⁻¹)*(n:ℝ)/(2*Real.sqrt W)=C₁*((n:ℝ)/Real.sqrt W) := by
    unfold C₁
    ring
  rw [hEx, mul_div_assoc C₀]
  let x := (n:ℝ)/W
  let y := (n:ℝ)/Real.sqrt W
  change C₁*y + C₀*x*(1/2) ≤ (C₀+C₁)*(x+y)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  calc
    _ ≤ C₁*y+C₀*x :=
      add_le_add_right (mul_le_of_le_one_right (mul_nonneg hC₀.le hx) (by norm_num)) _
    _ ≤ C₁*y+C₀*x+(C₀*y+C₁*x) :=
      le_add_of_nonneg_right (add_nonneg (mul_nonneg hC₀.le hy) (mul_nonneg hC₁ hx))
    _ = _ := by ring



theorem lintegral_crossoverDefectQuadratic_unitIndex {n : ℕ} (q c W : ℝ)
    (D : Finset (Fin n)) :
    let A := crossoverDefectPrecision q c D
    let M := A.submatrix (Prod.fst : Fin n × Unit → Fin n) Prod.fst
    (∫⁻ x : Fin n × Unit → ℝ, ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ M *ᵥ x)))) =
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W*(y ⬝ᵥ A *ᵥ y))) := by
  intro A M
  let p : Fin n × Unit ≃ Fin n := Equiv.prodUnique _ Unit
  let T := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) p
  have hMP : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft _ p
  let f (x : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-W*(x ⬝ᵥ A *ᵥ x)))
  have hf : Measurable f := by unfold f dotProduct Matrix.mulVec; fun_prop
  have hRead (x : Fin n × Unit → ℝ) : T x = x ∘ p.symm := by
    funext i
    have h := MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ ↦ ℝ) x (p.symm i)
    rwa [p.apply_symm_apply] at h
  refine (lintegral_congr (fun x ↦ ?_)).trans (hMP.lintegral_comp hf)
  have hQ : x ⬝ᵥ M *ᵥ x = (T x) ⬝ᵥ A *ᵥ (T x) := by
    change x ⬝ᵥ (A.submatrix p p) *ᵥ x = _
    rw [Matrix.submatrix_mulVec_equiv, hRead, dotProduct_comm x, ← dotProduct_comp_equiv_symm,
      dotProduct_comm]
  rw [hQ]

/-- The weighted completed Gaussian is bounded in units of the
original Gaussian with its sum fixed. The determinant comparison
costs a fixed factor for each removed coordinate. -/
theorem exists_crossoverCompletedScalarLikelihood_pinned_bounds {δ c P B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hc : 0 < c) (hc₁ : c ≤ 1) (hP : 0 < P) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ {n : ℕ} (e : Equiv.Perm (Fin (n+1))), (∀ i,e.symm i ≠ i) →
        ∀ {q W ε : ℝ}, 0 ≤ q → q ≤ 1-δ → 0 < W →
          4*B ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W → 0 < ε → ε ≤ r →
        ∀ (D I : Finset (Fin (n+1))) (s : ℝ), |s| ≤ P*W →
        let A := (crossoverDefectPrecision q c D).submatrix
          (Prod.fst : Fin (n+1) × Unit → Fin (n+1)) Prod.fst
        let F₀ := ginibreAdjacentSumOn I e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
        let F₁ := ginibreAdjacentSumOn I e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
        let K := ENNReal.ofReal (Real.sqrt ((min (δ/9) c)⁻¹ ^ (3*D.card)))
        let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1-q))))
        let U := ENNReal.ofReal (Real.exp (C*(((n+1:ℕ):ℝ)/W+((n+1:ℕ):ℝ)/Real.sqrt W))) * K * R *
          ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y
        ∀ F : EuclideanSpace ℝ (Fin (n+1) × Unit) → ℝ, (F = F₀ ∨ F = F₁) →
          (∫⁻ x : Fin (n+1) × Unit → ℝ, ENNReal.ofReal (Real.exp
            (-W*(x ⬝ᵥ A *ᵥ x) + (∑ i, (B*|x i|+B*(x i)^2)) + s*F (toLp 2 x)))) ≤ U := by
  obtain ⟨r,C,hr,hC,H⟩ := exists_crossoverCompletedScalarLikelihoodVolume_bounds (B := B)
    hδ hδ₁ hc hc₁ hP
  refine ⟨r,C,hr,hC,?_⟩
  intro n e he q W ε hq hBulk hW hB hWidth hε hCut D I s hs A F₀ F₁ K R U F hF
  have h := H e he hq hBulk hW hB hWidth hε hCut D I s hs F hF
  have hZ := lintegral_crossoverDefectQuadratic_le hq hδ hδ₁ hBulk hc hc₁ hW D
  have hq' : q < 1 := hBulk.trans_lt (sub_lt_self _ hδ)
  rw [lintegral_crossoverGaussian_release_sum n hq' hW] at hZ
  have heq := lintegral_crossoverDefectQuadratic_unitIndex q c W D
  dsimp only at h heq
  refine h.trans ((mul_le_mul' le_rfl (heq.trans_le hZ)).trans_eq ?_)
  simp only [U,K,R,mul_assoc]

end NHBandPoisson
