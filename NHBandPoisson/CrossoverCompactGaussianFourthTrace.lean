module

public import NHBandPoisson.CrossoverCompactGaussianPairCommutator
public import NHBandPoisson.CrossoverCompactGaussianTraceSquareProduct
public import NHBandPoisson.CrossoverCompactQuarticTraceWords
public import NHBandPoisson.CrossoverGaussianPairLinearCombination

/-! The fourth trace moment follows from the two cyclic mixed
moments and the Gaussian law of the sum and difference. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" k "]" => Fin k×Fin k
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => J[k]→ℝ

private theorem integrable_norm_fourth_crossoverGaussianPi (k : ℕ) :
    Integrable (fun x : V[k] ↦ ‖x‖^4) (Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)) := by
  let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
  let S (x : V[k]) := ∑ p,(x p)^2
  have hS (x : V[k]) : ‖x‖^2≤S x := by
    have h₀ : 0≤S x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h : ‖x‖≤Real.sqrt (S x) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt h₀,Real.norm_eq_abs,sq_abs]
      exact Finset.single_le_sum (fun j (_ : j∈Finset.univ) ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    exact (Real.sq_sqrt h₀) ▸ pow_le_pow_left₀ (norm_nonneg _) h 2
  have hLp : MemLp S 2 γ := by
    apply memLp_finsetSum
    intro i _
    exact (memLp_sq_gaussianReal_zero 1).comp_measurePreserving
      (measurePreserving_eval (fun _ : J[k] ↦ gaussianReal 0 1) i)
  have hI : Integrable (fun x : V[k] ↦ (S x)^2) γ :=
    (hLp.integrable_mul hLp).congr (ae_of_all _ fun x ↦ by change S x*S x=S x^2; rw [pow_two])
  apply hI.mono' (continuous_norm.pow 4).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖‖x‖^4‖≤S x^2
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),show (4:ℕ)=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (hS x) 2

private theorem integrable_norm_fourth_crossoverGaussianPi_pair (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    Integrable (fun x : V[k]×V[k] ↦ ‖x‖^4) (γ.prod γ) := by
  intro γ
  have h := integrable_norm_fourth_crossoverGaussianPi k
  have hI : Integrable (fun x : V[k]×V[k] ↦ ‖x.1‖^4+‖x.2‖^4) (γ.prod γ) :=
    (h.comp_fst γ).add (h.comp_snd γ)
  apply hI.mono' (continuous_norm.pow 4).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖‖x‖^4‖≤_
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with ha | ha
  · rw [max_eq_right ha]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left ha]
    exact le_add_of_nonneg_right (by positivity)

private theorem abs_trace_re_le_operator {k : ℕ} (A : M[k]) :
    |A.trace.re|≤(k:ℝ)*‖A‖ := by
  apply (Complex.abs_re_le_norm A.trace).trans
  unfold Matrix.trace
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ norm_entry_le_ginibreMatrixOperatorNorm A i i).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rfl))

private theorem continuous_traceRe_crossoverMatrix {k : ℕ} :
    Continuous (fun A : M[k] ↦ A.trace.re) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i)

set_option maxHeartbeats 13000000 in
private theorem crossoverCompactGaussianTraceFourth_pairAux (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let P := crossoverCompactFrobeniusCoordinates k
    ((∫ x : V[k],((P x)^4).trace.re ∂γ)=2*(k:ℝ)^3+k ∧
    (∀ a b : ℝ, Integrable (fun x : V[k]×V[k] ↦ ((P (a • x.1+b • x.2))^4).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],((P (a • x.1+b • x.2))^4).trace.re ∂γ.prod γ)=
        (a^2+b^2)^2*(2*(k:ℝ)^3+k))) ∧
    (Integrable (fun x : V[k]×V[k] ↦ (((P x.1)^2)*((P x.2)^2)).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],(((P x.1)^2)*((P x.2)^2)).trace.re ∂γ.prod γ)=(k:ℝ)^3) ∧
    (Integrable (fun x : V[k]×V[k] ↦ ((P x.1*P x.2)^2).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],((P x.1*P x.2)^2).trace.re ∂γ.prod γ)=(k:ℝ)) := by
  intro γ P
  let f (x : V[k]) := ((P x)^4).trace.re
  let g (x : V[k]×V[k]) := (((P x.1)^2)*((P x.2)^2)).trace.re
  let j (x : V[k]×V[k]) := ((P x.1*P x.2)^2).trace.re
  let K := (k:ℝ)^2
  let m := ∫ x,f x ∂γ
  let ν := γ.prod γ
  have hP (x : V[k]) : ‖P x‖≤K*‖x‖ := norm_crossoverCompactFrobeniusCoordinates_le x
  have hF : Continuous f := continuous_traceRe_crossoverMatrix.comp (P.continuous.pow 4)
  have hG : Continuous g := continuous_traceRe_crossoverMatrix.comp
    (((P.continuous.comp continuous_fst).pow 2).mul ((P.continuous.comp continuous_snd).pow 2))
  have hFi : Integrable f γ := by
    apply ((integrable_norm_fourth_crossoverGaussianPi k).const_mul ((k:ℝ)*K^4)).mono'
      hF.aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (k:ℝ)*‖(P x)^4‖ := abs_trace_re_le_operator _
      _ ≤ (k:ℝ)*(K*‖x‖)^4 := mul_le_mul_of_nonneg_left
        ((norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) (hP x) _)) (by positivity)
      _ = _ := by ring
  have hGi : Integrable g ν := by
    apply ((integrable_norm_fourth_crossoverGaussianPi_pair k).const_mul ((k:ℝ)*K^4)).mono'
      hG.aestronglyMeasurable
    apply ae_of_all
    intro x
    have hB₁ : ‖P x.1‖≤K*‖x‖ := (hP _).trans
      (mul_le_mul_of_nonneg_left (show ‖x.1‖≤‖x‖ from le_max_left _ _) (sq_nonneg _))
    have hB₂ : ‖P x.2‖≤K*‖x‖ := (hP _).trans
      (mul_le_mul_of_nonneg_left (show ‖x.2‖≤‖x‖ from le_max_right _ _) (sq_nonneg _))
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (k:ℝ)*‖(P x.1)^2*(P x.2)^2‖ := abs_trace_re_le_operator _
      _ ≤ (k:ℝ)*((K*‖x‖)^2*(K*‖x‖)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (norm_mul_le _ _).trans
        exact mul_le_mul ((norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hB₁ _))
          ((norm_pow_le' _ (by decide)).trans (pow_le_pow_left₀ (norm_nonneg _) hB₂ _)) (norm_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hGExp : (∫ x,g x ∂ν)=(k:ℝ)^3 := by
    rw [integral_prod g hGi]
    have hInner (x : V[k]) : (∫ y,g (x,y) ∂γ)=(k:ℝ)*ginibreHilbertSchmidtSq (P x) := by
      have h := integral_crossoverCompactGaussian_trace_sq_product 1 (P x)
        (isHermitian_crossoverCompactFrobeniusCoordinates x)
      change (∫ Y,((P x)^2*Y^2).trace.re ∂γ.map P)=_ at h
      have hc : Continuous (fun Y : M[k] ↦ ((P x)^2*Y^2).trace.re) :=
        continuous_traceRe_crossoverMatrix.comp (continuous_const.mul (continuous_id.pow 2))
      rw [integral_map P.continuous.measurable.aemeasurable hc.aestronglyMeasurable,NNReal.coe_one,mul_one] at h
      exact h
    change (∫ x : V[k], (∫ y : V[k], g (x,y) ∂γ) ∂γ)=_
    rw [show (fun x : V[k] ↦ ∫ y : V[k],g (x,y) ∂γ)=_ from funext hInner]
    simp only [P,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
    rw [integral_const_mul,integral_finsetSum]
    · have hOne (i : J[k]) : (∫ x : V[k],x i^2 ∂γ)=1 := by
        have he : MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) := measurePreserving_eval _ i
        have hs : Continuous (fun x : ℝ ↦ x^2) := continuous_id.pow 2
        have h := integral_map he.aemeasurable (hs.aestronglyMeasurable (μ:=γ.map (Function.eval i)))
        rw [he.map_eq] at h
        simpa only [NNReal.coe_one] using h.symm.trans (integral_sq_gaussianReal_zero 1)
      simp only [hOne,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      ring
    · intro i _
      exact ((memLp_sq_gaussianReal_zero 1).comp_measurePreserving
        (measurePreserving_eval (fun _ : J[k] ↦ gaussianReal 0 1) i)).integrable (by norm_num)
  have hJ (x : V[k]×V[k]) : j x=g x-(1/2:ℝ)*crossoverCompactStandardizedCommutator x :=
    crossover_trace_re_alternating_fourth (P x.1) (P x.2)
      (isHermitian_crossoverCompactFrobeniusCoordinates x.1) (isHermitian_crossoverCompactFrobeniusCoordinates x.2)
  have hCommI : Integrable (@crossoverCompactStandardizedCommutator k) ν :=
    integrable_crossoverCompactStandardizedCommutator_independent k
  have hJi : Integrable j ν := (hGi.sub (hCommI.const_mul (1/2:ℝ))).congr
    (ae_of_all _ fun x ↦ (hJ x).symm)
  have hJExp : (∫ x,j x ∂ν)=(k:ℝ) := by
    simp_rw [hJ]
    rw [integral_sub hGi (hCommI.const_mul (1/2:ℝ)),integral_const_mul,hGExp]
    rw [show (∫ x,crossoverCompactStandardizedCommutator x ∂ν)=_ from
      integral_crossoverCompactStandardizedCommutator_independent k]
    ring
  have hScale (a : ℝ) (x : V[k]) : f (a • x)=a^4*f x := by
    unfold f
    rw [map_smul]
    simp only [← Complex.coe_smul,smul_pow,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hRead (a b : ℝ) : (∫ x : V[k]×V[k],f (a • x.1+b • x.2) ∂ν)=(a^2+b^2)^2*m := by
    have hS : Measurable (fun x : V[k]×V[k] ↦ a • x.1+b • x.2) :=
      ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).measurable
    have hT : Measurable (fun x : V[k] ↦ Real.sqrt (a^2+b^2) • x) :=
      ((continuous_id : Continuous (id : V[k] → V[k])).const_smul (Real.sqrt (a^2+b^2))).measurable
    rw [← integral_map hS.aemeasurable hF.aestronglyMeasurable,
      show ν.map (fun x : V[k]×V[k] ↦ a • x.1+b • x.2)=_ from
        map_crossoverGaussianPair_linearCombination a b,
      integral_map hT.aemeasurable hF.aestronglyMeasurable]
    have hRoot : (Real.sqrt (a^2+b^2))^4=(a^2+b^2)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))]
    simp_rw [hScale,integral_const_mul,hRoot]
    rfl
  have hReadI (a b : ℝ) : Integrable (fun x : V[k]×V[k] ↦ f (a • x.1+b • x.2)) ν := by
    let S (x : V[k]×V[k]) := a • x.1+b • x.2
    let W (x : V[k]) := Real.sqrt (a^2+b^2) • x
    have hW : Measurable W := ((continuous_id : Continuous (id : V[k] → V[k])).const_smul (Real.sqrt (a^2+b^2))).measurable
    have hS : Measurable S := ((continuous_fst.const_smul a).add (continuous_snd.const_smul b)).measurable
    have hI : Integrable (fun x ↦ f (W x)) γ :=
      (hFi.const_mul ((Real.sqrt (a^2+b^2))^4)).congr (ae_of_all _ fun x ↦ (hScale _ x).symm)
    have hMap : ν.map S=γ.map W := map_crossoverGaussianPair_linearCombination a b
    change Integrable (f ∘ S) ν
    rw [← integrable_map_measure hF.aestronglyMeasurable hS.aemeasurable,hMap,
      integrable_map_measure hF.aestronglyMeasurable hW.aemeasurable]
    exact hI
  have h₁ : (∫ x : V[k]×V[k],f x.1 ∂ν)=m := by
    change (∫ x : V[k]×V[k],f x.1 ∂γ.prod γ)=_
    rw [integral_fun_fst f,probReal_univ,one_smul]
  have h₂ : (∫ x : V[k]×V[k],f x.2 ∂ν)=m := by
    change (∫ x : V[k]×V[k],f x.2 ∂γ.prod γ)=_
    rw [integral_fun_snd f,probReal_univ,one_smul]
  have hEven (x : V[k]×V[k]) : f (x.1+x.2)+f (x.1-x.2)=
      2*(f x.1+f x.2+4*g x+2*j x) := by
    have h := congrArg Complex.re (crossover_trace_even_fourth_sum (P x.1) (P x.2))
    norm_num [Complex.add_re,Complex.mul_re] at h
    simpa only [f,g,j,map_add,map_sub] using h
  have hEvenI := congrArg (fun f : V[k]×V[k]→ℝ ↦ ∫ x,f x ∂ν) (funext hEven)
  have ha : Integrable (fun x : V[k]×V[k] ↦ f (x.1+x.2)) ν := by
    simpa only [one_smul] using hReadI 1 1
  have hb : Integrable (fun x : V[k]×V[k] ↦ f (x.1-x.2)) ν := by
    simpa only [one_smul,neg_one_smul,← sub_eq_add_neg] using hReadI 1 (-1)
  have hAdd : (∫ x : V[k]×V[k],f (x.1+x.2) ∂ν)=4*m := by
    simpa only [one_smul,show ((1:ℝ)^2+1^2)^2=4 by norm_num] using hRead 1 1
  have hSub : (∫ x : V[k]×V[k],f (x.1-x.2) ∂ν)=4*m := by
    simpa only [one_smul,neg_one_smul,← sub_eq_add_neg,show ((1:ℝ)^2+(-1)^2)^2=4 by norm_num] using hRead 1 (-1)
  erw [integral_add ha hb,hAdd,hSub,integral_const_mul,
    integral_add (((hFi.comp_fst _).add (hFi.comp_snd _)).add (hGi.const_mul (4:ℝ))) (hJi.const_mul (2:ℝ)),
    integral_add ((hFi.comp_fst _).add (hFi.comp_snd _)) (hGi.const_mul (4:ℝ)),
    integral_add (hFi.comp_fst _) (hFi.comp_snd _),h₁,h₂,integral_const_mul,integral_const_mul,hGExp,hJExp] at hEvenI
  have hm : m=2*(k:ℝ)^3+k := by linarith
  refine ⟨⟨hm,fun a b ↦ ⟨hReadI a b,?_⟩⟩,⟨hGi,hGExp⟩,⟨hJi,hJExp⟩⟩
  change (∫ x : V[k]×V[k],f (a • x.1+b • x.2) ∂ν)=_
  rw [hRead,hm]

theorem integral_crossoverCompactGaussianTraceFourth_standard (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let P := crossoverCompactFrobeniusCoordinates k
    (∫ x : V[k],((P x)^4).trace.re ∂γ)=2*(k:ℝ)^3+k :=
  (crossoverCompactGaussianTraceFourth_pairAux k).1.1

theorem integrable_and_integral_crossoverCompactGaussianTraceFourth_linearCombination (k : ℕ) (a b : ℝ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let P := crossoverCompactFrobeniusCoordinates k
    Integrable (fun x : V[k]×V[k] ↦ ((P (a • x.1+b • x.2))^4).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],((P (a • x.1+b • x.2))^4).trace.re ∂γ.prod γ)=
        (a^2+b^2)^2*(2*(k:ℝ)^3+k) :=
  (crossoverCompactGaussianTraceFourth_pairAux k).1.2 a b

theorem integrable_and_integral_crossoverCompactGaussianTraceMixedSquare (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let P := crossoverCompactFrobeniusCoordinates k
    Integrable (fun x : V[k]×V[k] ↦ (((P x.1)^2)*((P x.2)^2)).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],(((P x.1)^2)*((P x.2)^2)).trace.re ∂γ.prod γ)=(k:ℝ)^3 :=
  (crossoverCompactGaussianTraceFourth_pairAux k).2.1

theorem integrable_and_integral_crossoverCompactGaussianTraceAlternating (k : ℕ) :
    let γ := Measure.pi (fun _ : J[k] ↦ gaussianReal 0 1)
    let P := crossoverCompactFrobeniusCoordinates k
    Integrable (fun x : V[k]×V[k] ↦ ((P x.1*P x.2)^2).trace.re) (γ.prod γ) ∧
      (∫ x : V[k]×V[k],((P x.1*P x.2)^2).trace.re ∂γ.prod γ)=(k:ℝ) :=
  (crossoverCompactGaussianTraceFourth_pairAux k).2.2

end NHBandPoisson
