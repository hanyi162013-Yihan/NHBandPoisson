module

public import NHBandPoisson.CrossoverCompactHeatChartConvergence
public import NHBandPoisson.GaussianProductSquareSumBound
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! The common mass of the compact heat chart and the Gaussian
has deficit of order the heat-step time. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

private theorem integral_gaussianPi_one_add_sum_sq
    (γ : Measure (I→ℝ)) (hγ : γ=Measure.pi (fun _ : I ↦ gaussianReal 0 1)) :
    let S (x : I→ℝ) := 1+∑ i,x i^2
    Integrable S γ ∧ (∫ x,S x ∂γ)=1+(Fintype.card I:ℝ) := by
  subst γ
  intro S
  let ν := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  have hEval (i : I) : MeasurePreserving (Function.eval i) ν (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i
  have hU : MemLp (id : ℝ→ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hI (i : I) : Integrable (fun x : I→ℝ ↦ x i^2) ν :=
    (hU.comp_measurePreserving (hEval i)).integrable_sq
  have hM (i : I) : (∫ x : I→ℝ,x i^2 ∂ν)=1 := by
    have h := integral_map (μ := ν) (hEval i).aemeasurable ((continuous_id.pow 2).aestronglyMeasurable)
    rw [(hEval i).map_eq] at h
    change (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=(∫ x : I→ℝ,x i^2 ∂ν) at h
    rw [integral_sq_gaussianReal_zero,NNReal.coe_one] at h
    exact h.symm
  have hSum : Integrable (fun x : I→ℝ ↦ ∑ i,x i^2) ν := integrable_finsetSum _ (fun i _ ↦ hI i)
  refine ⟨(integrable_const _).add hSum,?_⟩
  change (∫ x : I→ℝ,1+∑ i,x i^2 ∂ν)=_
  have hRead := integral_add (integrable_const (μ:=ν) (1:ℝ)) hSum
  change (∫ x : I→ℝ,1+∑ i,x i^2 ∂ν)=(∫ _ : I→ℝ,(1:ℝ) ∂ν)+∫ x,∑ i,x i^2 ∂ν at hRead
  rw [hRead,integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ ↦ hI i)]
  simp [hM]

set_option maxHeartbeats 4100000 in
theorem exists_crossoverCompactHeatGaussianChart_overlap_rate (k : ℕ) :
    ∃ ε₀>0,∀ ε∈Ioc (0:ℝ) ε₀,∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ t : ℝ,0<t → t≤T →
      let γ := Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
      1-(∫⁻ x,min (ENNReal.ofReal (crossoverCompactHeatGaussianChart t ε x)) 1 ∂γ)≤
        ENNReal.ofReal (C*t) := by
  obtain ⟨T,ε₀,A,hT,hε₀,hA,H⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  refine ⟨ε₀,hε₀,fun ε hε ↦ ?_⟩
  let C := max A ε⁻¹
  have hC : 0<C := hA.trans_le (le_max_left _ _)
  refine ⟨T,C*(1+(k*k:ℕ)),hT,by positivity,?_⟩
  intro t ht htT γ
  let X := Fin k×Fin k→ℝ
  let S (x : X) := 1+∑ p,x p^2
  let R := crossoverCompactHeatGaussianChart (k:=k) t ε
  let F (x : X) := min (ENNReal.ofReal (R x)) 1
  have hM : Measurable F := (measurable_crossoverCompactHeatGaussianChart _ _).ennreal_ofReal.min measurable_const
  have hF (x : X) : F x≤1 := min_le_right _ _
  have hFin : (∫⁻ x,F x ∂γ)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by simpa only [lintegral_const,measure_univ,mul_one]
      using (lintegral_mono hF : (∫⁻ x,F x ∂γ)≤∫⁻ _x,(1:ℝ≥0∞) ∂γ))
  have hPoint (x : X) : 1-F x≤ENNReal.ofReal (C*t*S x) := by
    have hS : 0≤S x := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hx : t*(∑ p,x p^2)<ε
    · have hR : R x=crossoverCompactHeatGaussianDensity t x := ite_eq_left hx
      obtain ⟨hp,hl⟩ := H t ht htT x (hx.trans_le hε.2)
      have hNon : 0≤min (R x) 1 := le_min (hR.symm ▸ hp.le) zero_le_one
      unfold F
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_min,← ENNReal.ofReal_sub _ hNon]
      apply ENNReal.ofReal_le_ofReal
      have h : 1-min (R x) 1≤|Real.log (R x)| := by
        rcases le_total (R x) 1 with h | h
        · rw [min_eq_left h]
          have hlog := Real.log_le_sub_one_of_pos (hR.symm ▸ hp)
          linarith only [hlog,neg_le_abs (Real.log (R x))]
        · rw [min_eq_right h,sub_self]
          exact abs_nonneg _
      rw [hR] at h ⊢
      exact h.trans (hl.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le) hS))
    · have hR : R x=0 := ite_eq_right hx
      unfold F
      rw [hR,ENNReal.ofReal_zero,min_eq_left zero_le,tsub_zero]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h : 1≤ε⁻¹*(t*(∑ p,x p^2)) := calc
        _ = ε⁻¹*ε := (inv_mul_cancel₀ hε.1.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hx) (inv_nonneg.mpr hε.1.le)
      refine h.trans ?_
      have hA' : ε⁻¹≤C := le_max_right _ _
      have hE : (∑ p,x p^2)≤S x := le_add_of_nonneg_left zero_le_one
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA' ht.le) hE
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hI := integral_gaussianPi_one_add_sum_sq γ rfl
  have hG : Integrable (fun x : X ↦ C*t*S x) γ := hI.1.const_mul _
  have hG₀ : ∀ᵐ x ∂γ,0≤C*t*S x :=
    ae_of_all _ (fun x ↦ mul_nonneg (mul_nonneg hC.le ht.le)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hSub := lintegral_sub (μ := γ) hM hFin (ae_of_all _ hF)
  change (∫⁻ x,1-F x ∂γ)=(∫⁻ _x,(1:ℝ≥0∞) ∂γ)-(∫⁻ x,F x ∂γ) at hSub
  rw [lintegral_const,measure_univ,mul_one] at hSub
  rw [← hSub]
  refine (lintegral_mono hPoint).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hG hG₀,integral_const_mul,hI.2,
    Fintype.card_prod,Fintype.card_fin]
  congr 1
  ring

end NHBandPoisson
