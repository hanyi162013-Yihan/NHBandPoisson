module

public import NHBandPoisson.PhaseTensorMonomial

/-! The dimension-free prefix bound for polynomials under the product
of the centered tilted phase laws. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson

noncomputable def phaseMonomial {n : ℕ} (k : Fin n → ℕ) (x : Fin n → ℝ) : ℂ :=
  ∏ i, phaseAtAngle (x i)^(k i)

noncomputable def phasePrefixFunction {n : ℕ} (j : Fin n) (x : Fin n → ℝ) : ℂ :=
  ∏ i, if i≤j then phaseAtAngle (x i) else 1

noncomputable def phasePrefixMultiplier {n : ℕ} (v₀ : ℂ) (v : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  v₀+∑ j, v j*phasePrefixFunction j x

theorem phaseMonomial_prefixRaise {n : ℕ} (k : Fin n → ℕ) (j : Fin n) (x : Fin n → ℝ) :
    phaseMonomial (phasePrefixRaise k j) x=phasePrefixFunction j x*phaseMonomial k x := by
  unfold phaseMonomial phasePrefixFunction
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i≤j
  · simp [phasePrefixRaise,h,pow_succ']
  · simp [phasePrefixRaise,h]

noncomputable def phaseProductPolynomial {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (x : Fin n → ℝ) : ℂ :=
  ∑ r, c r*phaseMonomial (k r) x

noncomputable def phaseTensorPolynomial {n : ℕ} {I : Type*} [Fintype I]
    (a : Fin n → ℝ) (c : I → ℂ) (k : I → Fin n → ℕ) : phaseTensorProduct n a :=
  ∑ r, c r • phaseTensorMonomial n a (k r)

noncomputable def phaseProductL2Norm {n : ℕ} (a : Fin n → ℝ) (F : (Fin n → ℝ) → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖F x‖^2 ∂phaseProductAngleLaw a)

private theorem norm_phaseProductL2_of_ae {n : ℕ} {a : Fin n → ℝ}
    (X : phaseTensorProduct n a) (F : (Fin n → ℝ) → ℂ)
    (h : ⇑(phaseTensorToProductL2 n a X)=ᵐ[phaseProductAngleLaw a] F) :
    ‖X‖=phaseProductL2Norm a F := by
  rw [← (phaseTensorToProductL2 n a).norm_map X,phaseProductL2Norm]
  have hI := sq_norm_L2_eq_integral_norm_sq (phaseTensorToProductL2 n a X)
  rw [integral_congr_ae (h.mono (fun x hx ↦
    show ‖phaseTensorToProductL2 n a X x‖^2=‖F x‖^2 from congrArg (fun z : ℂ ↦ ‖z‖^2) hx))] at hI
  rw [← hI,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

private theorem ae_productIntegral_sum_smul {n : ℕ} {a : Fin n → ℝ} {I : Type*} [Fintype I]
    (c : I → ℂ) (f : I → Lp ℂ 2 (phaseProductAngleLaw a))
    (F : I → (Fin n → ℝ) → ℂ) (h : ∀ i, ⇑(f i)=ᵐ[phaseProductAngleLaw a] F i) :
    ⇑(∑ i, c i • f i)=ᵐ[phaseProductAngleLaw a] fun x ↦ ∑ i, c i*F i x := by
  have h₁ := Lp.coeFn_finsetSum Finset.univ (fun i ↦ c i • f i)
  have h₂ := eventually_all.mpr (fun i ↦ Lp.coeFn_smul (c i) (f i))
  have h₃ := eventually_all.mpr h
  filter_upwards [h₁,h₂,h₃] with x hx hs ht
  change (⇑(∑ i, c i • f i) : (Fin n → ℝ) → ℂ) x=_
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [hs i,Pi.smul_apply,ht i,smul_eq_mul])

theorem phaseTensorToProductL2_polynomial_ae {n : ℕ} {I : Type*} [Fintype I]
    (a : Fin n → ℝ) (c : I → ℂ) (k : I → Fin n → ℕ) :
    ⇑(phaseTensorToProductL2 n a (phaseTensorPolynomial a c k))=ᵐ[phaseProductAngleLaw a]
      phaseProductPolynomial c k := by
  simp only [phaseTensorPolynomial,map_sum,map_smul]
  exact ae_productIntegral_sum_smul c _ _ (fun i ↦ phaseTensorToProductL2_monomial_ae n a (k i))

theorem phaseTensorPolynomial_mem_positiveRange (D : ℕ) {n : ℕ} {I : Type*} [Fintype I]
    (a : Fin n → ℝ) (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseTensorPolynomial a c k∈phaseTensorPositivePolynomialRange D n a := by
  unfold phaseTensorPolynomial
  exact Submodule.sum_mem _ (fun r _ ↦ Submodule.smul_mem _ _
    (phaseTensorMonomial_mem_positiveRange D n a (k r) (hk r)))

theorem phaseTensorPrefixMaps_one_polynomial (D : ℕ) {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0≤a i)
    {I : Type*} [Fintype I] (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, k r i≤D) (j : Fin n) :
    phaseTensorPrefixMaps D 1 n a ha j (phaseTensorPolynomial a c k)=
      phaseTensorPolynomial a c (fun r ↦ phasePrefixRaise (k r) j) := by
  simp only [phaseTensorPolynomial,map_sum,map_smul]
  exact Finset.sum_congr rfl (fun r _ ↦ by rw [phaseTensorPrefixMaps_one_monomial D n a ha j _ (hk r)])

theorem phaseProductPolynomial_prefixRaise {n : ℕ} {I : Type*} [Fintype I] (c : I → ℂ)
    (k : I → Fin n → ℕ) (j : Fin n) (x : Fin n → ℝ) :
    phaseProductPolynomial c (fun r ↦ phasePrefixRaise (k r) j) x=
      phasePrefixFunction j x*phaseProductPolynomial c k x := by
  unfold phaseProductPolynomial
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ ↦ by rw [phaseMonomial_prefixRaise]; ring)

theorem phaseProductL2Norm_prefixMultiplier_le (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseProductL2Norm a (fun x ↦ phasePrefixMultiplier v₀ v x*phaseProductPolynomial c k x)≤
      (‖v₀‖+phaseRealInterpolationConstant D*Real.sqrt
        (3*(∑ i, ‖v i‖^2*phaseDilationSquareBound D (a i))))*
      phaseProductL2Norm a (phaseProductPolynomial c k) := by
  let X := phaseTensorPolynomial a c k
  let Y (i : Fin n) := phaseTensorPrefixMaps D 1 n a ha i X
  let S := ∑ i, v i • Y i
  let T := v₀ • X+S
  let F := phaseTensorToProductL2 n a
  let P := phaseProductPolynomial c k
  have hF : ⇑(F X)=ᵐ[phaseProductAngleLaw a] P := phaseTensorToProductL2_polynomial_ae a c k
  have hY (i : Fin n) : ⇑(F (Y i))=ᵐ[phaseProductAngleLaw a] fun x ↦ phasePrefixFunction i x*P x := by
    unfold Y X
    rw [phaseTensorPrefixMaps_one_polynomial D a ha c k (fun r j ↦ (hk r j).2)]
    exact (phaseTensorToProductL2_polynomial_ae a c _).mono
      (fun x hx ↦ hx.trans (phaseProductPolynomial_prefixRaise c k i x))
  have hS : ⇑(F S)=ᵐ[phaseProductAngleLaw a] fun x ↦ ∑ i, v i*(phasePrefixFunction i x*P x) := by
    simp only [S,map_sum,map_smul]
    exact ae_productIntegral_sum_smul v _ _ hY
  have hT : ⇑(F T)=ᵐ[phaseProductAngleLaw a] fun x ↦ phasePrefixMultiplier v₀ v x*P x := by
    simp only [T,map_add,map_smul]
    filter_upwards [hF,hS,Lp.coeFn_add (v₀ • F X) (F S),Lp.coeFn_smul v₀ (F X)] with x hf hs hAdd hsmul
    change (⇑(v₀ • F X+F S) : (Fin n → ℝ) → ℂ) x=_
    rw [hAdd,Pi.add_apply,hsmul,Pi.smul_apply,hf,hs,smul_eq_mul]
    simp only [phasePrefixMultiplier,add_mul,Finset.sum_mul,mul_assoc]
  rw [← norm_phaseProductL2_of_ae T _ hT,← norm_phaseProductL2_of_ae X _ hF]
  have hBound := norm_sum_phaseTensorPrefixMaps_one_le D n a ha v X
    (phaseTensorPolynomial_mem_positiveRange D a c k hk)
  calc
    ‖T‖≤‖v₀ • X‖+‖S‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,add_mul,mul_assoc]
      exact add_le_add le_rfl (by simpa only [mul_assoc] using hBound)

end NHBandPoisson
