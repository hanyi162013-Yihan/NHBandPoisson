module

public import NHBandPoisson.ExpandedPhaseDilation
public import NHBandPoisson.PhaseProductMultiplier

/-! Lemma 8.1, Step 3. Use the compressed dilation and its adjoint
on each tensor coordinate, then apply the compensated inner-product
identity and interpolate the parameter back to one. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped TensorProduct InnerProductSpace ENNReal

namespace NHBandPoisson.ExpandedPhase

theorem norm_phaseTensorPrefixMaps_le (D : ℕ) {t : ℂ} (ht : ‖t‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (j : Fin n) :
    ‖phaseTensorPrefixMaps D t n a ha j‖≤Real.sqrt (dilationBound D (a j)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [phaseTensorPrefixMaps]
    let M := phaseAngleMulUnitary (a 0)
    have hM : ‖M.toLinearIsometry.toContinuousLinearMap‖≤1 :=
      M.toLinearIsometry.norm_toContinuousLinearMap_le
    have h := norm_phasePrefixTensorMaps_le _ _
      (phaseTensorPrefixMaps D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) hM _
      (norm_phaseDilationWithPhase_le D (ha 0) ht)
      (fun i ↦ Real.sqrt (dilationBound D (a i.succ)))
      (ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) j
    refine h.trans_eq ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp

theorem norm_phaseTensorPrefixDual_le (D : ℕ) {t : ℝ} (ht : ‖(t:ℂ)‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (j : Fin n) :
    ‖phaseTensorPrefixDual D t n a ha j‖≤Real.sqrt (dilationBound D (a j)) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [phaseTensorPrefixDual]
    let M := (phaseAngleMulUnitary (a 0)).symm
    have hM : ‖M.toLinearIsometry.toContinuousLinearMap‖≤1 :=
      M.toLinearIsometry.norm_toContinuousLinearMap_le
    have hR : ‖(phaseDilationWithPhase D (ha 0) (t:ℂ)).adjoint‖≤
        Real.sqrt (dilationBound D (a 0)) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact norm_phaseDilationWithPhase_le D (ha 0) ht
    have h := norm_phasePrefixTensorMaps_le _ _
      (phaseTensorPrefixDual D t n (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) hM _ hR
      (fun i ↦ Real.sqrt (dilationBound D (a i.succ)))
      (ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)) j
    refine h.trans_eq ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp

theorem sq_norm_sum_phaseTensorPrefixMaps_le (D : ℕ) {t : ℝ} (ht : t≤0) (ht' : ‖(t:ℂ)‖≤2)
    (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i) (v : Fin n → ℂ)
    (x : phaseTensorProduct n a) (hx : x∈phaseTensorPositivePolynomialRange D n a) :
    ‖∑ i, v i • phaseTensorPrefixMaps D (t:ℂ) n a ha i x‖^2≤
      (1-t)*(∑ i, ‖v i‖^2*dilationBound D (a i))*‖x‖^2 := by
  let N (i : Fin n) := Real.sqrt (dilationBound D (a i))
  have hA (i : Fin n) : ‖phaseTensorPrefixMaps D (t:ℂ) n a ha i x‖≤N i*‖x‖ :=
    ((phaseTensorPrefixMaps D (t:ℂ) n a ha i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_phaseTensorPrefixMaps_le D ht' n a ha i) (norm_nonneg _))
  have hB (i : Fin n) : ‖phaseTensorPrefixDual D t n a ha i x‖≤N i*‖x‖ :=
    ((phaseTensorPrefixDual D t n a ha i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_phaseTensorPrefixDual_le D ht' n a ha i) (norm_nonneg _))
  have h := sq_norm_weighted_pairSum_le N v x t ht hA hB
    (fun i j hij ↦ inner_phaseTensorPrefixMaps_compensated D t n a ha i j hij x x hx hx)
  simpa only [N,Real.sq_sqrt (dilationBound_nonneg D (ha _))] using h

theorem norm_sum_phaseTensorPrefixMaps_one_le (D n : ℕ)
    (a : Fin n → ℝ) (ha : ∀ j, 0≤a j) (v : Fin n → ℂ)
    (x : phaseTensorProduct n a) (hx : x∈phaseTensorPositivePolynomialRange D n a) :
    ‖∑ i, v i • phaseTensorPrefixMaps D 1 n a ha i x‖≤phaseRealInterpolationConstant D*
      Real.sqrt (3*(∑ i, ‖v i‖^2*dilationBound D (a i)))*‖x‖ := by
  let s := ∑ i, ‖v i‖^2*dilationBound D (a i)
  let B := Real.sqrt (3*s)*‖x‖
  let J := Icc (-2:ℝ) (-1)
  have hs : 0≤s := Finset.sum_nonneg (fun i _ ↦
    mul_nonneg (sq_nonneg _) (dilationBound_nonneg D (ha i)))
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨p,hp⟩ := exists_sum_phaseTensorPrefixMaps_eq_vectorPolynomialEval D n a ha v x
  have hU (t : ℝ) (ht : t∈J) : ‖vectorPolynomialEval p (t:ℂ)‖≤B := by
    rw [← hp (t:ℂ)]
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    have ht₀ : t≤0 := ht.2.trans (by norm_num)
    have ht₂ : ‖(t:ℂ)‖≤2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos ht₀]; linarith [ht.1]
    calc
      _ ≤ (1-t)*s*‖x‖^2 := sq_norm_sum_phaseTensorPrefixMaps_le D ht₀ ht₂ n a ha v x hx
      _ ≤ B^2 := by
        dsimp [B]
        rw [mul_pow,Real.sq_sqrt (by positivity : 0≤3*s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hs) (sq_nonneg _)
  have hVol : (volume : Measure ℝ).real J = 1 := by
    norm_num [J,Measure.real,Real.volume_Icc]
  have hI : (∫ t in J, ‖vectorPolynomialEval p (t:ℂ)‖)≤B := by
    calc
      _ ≤ ∫ _ in J, B := by
        apply setIntegral_mono_on
          (((continuous_vectorPolynomialEval p).comp Complex.continuous_ofReal).norm.continuousOn.integrableOn_compact
            isCompact_Icc) (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
        exact hU
      _ = B := by rw [setIntegral_const,hVol,one_smul]
  have hE : ‖vectorPolynomialEval p 1‖≤phaseRealInterpolationConstant D*
      ∫ t in J, ‖vectorPolynomialEval p (t:ℂ)‖ := by
    have h := norm_vectorPolynomialEval_le_integral_realInterval p (u := -2) (v := -1)
      (by norm_num) (by norm_num) (by norm_num) 1 (by simp)
    norm_num [phaseRealInterpolationConstant] at h ⊢
    exact h
  rw [hp 1]
  simpa only [B,mul_assoc] using hE.trans
    (mul_le_mul_of_nonneg_left hI (by unfold phaseRealInterpolationConstant; positivity))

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
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [hs i,Pi.smul_apply,ht i,smul_eq_mul])

theorem phaseProductL2Norm_prefixMultiplier_le (D : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (v₀ : ℂ) (v : Fin n → ℂ) {I : Type*} [Fintype I]
    (c : I → ℂ) (k : I → Fin n → ℕ) (hk : ∀ r i, 0<k r i ∧ k r i≤D) :
    phaseProductL2Norm a (fun x ↦ phasePrefixMultiplier v₀ v x*phaseProductPolynomial c k x)≤
      (‖v₀‖+phaseRealInterpolationConstant D*Real.sqrt
        (3*(∑ i, ‖v i‖^2*dilationBound D (a i))))*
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

end NHBandPoisson.ExpandedPhase
