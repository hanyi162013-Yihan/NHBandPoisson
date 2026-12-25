module

public import NHBandPoisson.CrossoverBulkCompactTraceConjugationMean
public import NHBandPoisson.CrossoverProbabilityMeanConvergence
public import NHBandPoisson.GinibrePositiveFrameLocalExpansion

/-! Fourth moments of the site logarithms bound the second moments of
every accumulated trace lag, allowing probability comparisons in mean. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology Matrix.Norms.L2Operator Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem measurable_crossoverBulkCompactTraceLag {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω→J[l]→M) (hY : Measurable Y) (d : J[l]) :
    Measurable (fun x ↦ crossoverBulkCompactTraceLag (Y x) d) :=
  Finset.measurable_sum _ fun i _ ↦ continuous_id.matrix_trace.measurable.comp
    (((measurable_pi_apply i).comp hY).mul ((measurable_pi_apply (i+d)).comp hY))

private theorem norm_trace_le_rank_mul_l2_local (A : M) :
    ‖A.trace‖≤((k+1:ℕ):ℝ)*‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i : Fin (k+1),‖A i i‖)≤∑ _i : Fin (k+1),‖A‖ := Finset.sum_le_sum fun i _ ↦ by
      let v : EuclideanSpace ℂ (Fin (k+1)) := PiLp.single 2 i 1
      have hv : ‖v‖=1 := by simp [v,PiLp.norm_single]
      have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin (k+1)) ℂ).symm (A *ᵥ ⇑v)) i).trans
        (A.l2_opNorm_mulVec v)
      rw [hv,mul_one] at h
      simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
    _ = _ := by simp [nsmul_eq_mul]

theorem norm_crossoverBulkCompactTraceLag_le (Y : J[l]→M) (d : J[l]) :
    ‖crossoverBulkCompactTraceLag Y d‖≤(k+1:ℝ)*∑ i,‖Y i‖^2 := by
  have h (i : J[l]) : ‖(Y i*Y (i+d)).trace‖≤(k+1:ℝ)*((‖Y i‖^2+‖Y (i+d)‖^2)/2) := by
    refine (norm_trace_le_rank_mul_l2_local _).trans ?_
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    nlinarith only [sq_nonneg (‖Y i‖-‖Y (i+d)‖)]
  unfold crossoverBulkCompactTraceLag
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  have hShift : (∑ i,‖Y (i+d)‖^2)=∑ i,‖Y i‖^2 :=
    Equiv.sum_comp (Equiv.addRight d) (fun i ↦ ‖Y i‖^2)
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hShift]
  ring

theorem sq_norm_crossoverBulkCompactTraceLag_le (Y : J[l]→M) (d : J[l]) :
    ‖crossoverBulkCompactTraceLag Y d‖^2≤(k+1:ℝ)^2*(l+1:ℝ)*∑ i,‖Y i‖^4 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_crossoverBulkCompactTraceLag_le Y d) 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J[l])
    (fun i ↦ ‖Y i‖^2) (fun _ ↦ (1:ℝ))
  simp only [mul_one,one_pow,← pow_mul,show 2*2=4 by decide,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [mul_pow,mul_assoc,mul_comm (l+1:ℝ)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem integrable_sq_and_integral_sq_crossoverBulkCompactTraceLag_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω→J[l]→M)
    (hX : Measurable X) (hY : Measurable Y)
    (hX₄ : Integrable (fun x ↦ ∑ i,‖X x i‖^4) μ)
    (hY₄ : Integrable (fun x ↦ ∑ i,‖Y x i‖^4) μ) (d : J[l]) :
    let F (x : Ω) := crossoverBulkCompactTraceLag (X x) d-crossoverBulkCompactTraceLag (Y x) d
    Integrable (fun x ↦ ‖F x‖^2) μ ∧
      (∫ x,‖F x‖^2 ∂μ)≤(2*(k+1:ℝ)^2*(l+1:ℝ))*
        ((∫ x,∑ i,‖X x i‖^4 ∂μ)+(∫ x,∑ i,‖Y x i‖^4 ∂μ)) := by
  intro F
  let C := 2*(k+1:ℝ)^2*(l+1:ℝ)
  have hF : Measurable F := (measurable_crossoverBulkCompactTraceLag X hX d).sub
    (measurable_crossoverBulkCompactTraceLag Y hY d)
  have hBound (x : Ω) : ‖F x‖^2≤C*((∑ i,‖X x i‖^4)+(∑ i,‖Y x i‖^4)) := by
    let S := crossoverBulkCompactTraceLag (X x) d
    let T := crossoverBulkCompactTraceLag (Y x) d
    have h : (‖S‖+‖T‖)^2≤2*(‖S‖^2+‖T‖^2) := by nlinarith only [sq_nonneg (‖S‖-‖T‖)]
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le S T) 2).trans h).trans ?_
    have h' := mul_le_mul_of_nonneg_left (add_le_add
      (sq_norm_crossoverBulkCompactTraceLag_le (X x) d)
      (sq_norm_crossoverBulkCompactTraceLag_le (Y x) d)) (by norm_num : 0≤(2:ℝ))
    exact h'.trans_eq (by unfold C; ring)
  have hE := (hX₄.add hY₄).const_mul C
  have hI := hE.mono' (hF.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hBound x)
  refine ⟨hI,(integral_mono hI hE hBound).trans_eq ?_⟩
  change (∫ x,C*((∑ i,‖X x i‖^4)+(∑ i,‖Y x i‖^4)) ∂μ)=_
  rw [integral_const_mul,integral_add hX₄ hY₄]

set_option maxHeartbeats 5400000 in
theorem tendsto_integral_norm_crossoverBulkCompactTraceLag_sub_of_probability
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (μ : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (μ n)]
    (l : ℕ→ℕ) (X Y : ∀ n,Ω n→J[l n]→M) (hX : ∀ n,Measurable (X n))
    (hY : ∀ n,Measurable (Y n))
    {B : ℝ} (hB : 0≤B)
    (hFourth : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,‖X n x i‖^4) (μ n) ∧
      Integrable (fun x ↦ ∑ i,‖Y n x i‖^4) (μ n) ∧
      (l n+1:ℝ)*((∫ x,∑ i,‖X n x i‖^4 ∂μ n)+(∫ x,∑ i,‖Y n x i‖^4 ∂μ n))≤B)
    (d : ∀ n,J[l n])
    (hProb : ∀ ε>0,Tendsto (fun n ↦ (μ n).real {x |
      ε<‖crossoverBulkCompactTraceLag (X n x) (d n)-crossoverBulkCompactTraceLag (Y n x) (d n)‖})
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x,
      ‖crossoverBulkCompactTraceLag (X n x) (d n)-crossoverBulkCompactTraceLag (Y n x) (d n)‖ ∂μ n)
      atTop (𝓝 0) := by
  simpa only [sub_zero] using tendsto_integral_norm_sub_const_of_probability_of_sq μ
    (fun n x ↦ crossoverBulkCompactTraceLag (X n x) (d n)-crossoverBulkCompactTraceLag (Y n x) (d n))
    (0:ℂ) (fun n ↦ (measurable_crossoverBulkCompactTraceLag (X n) (hX n) (d n)).sub
      (measurable_crossoverBulkCompactTraceLag (Y n) (hY n) (d n)))
    (fun ε hε ↦ by simpa only [sub_zero] using hProb ε hε)
    (show 0≤2*(k+1:ℝ)^2*B by positivity) (by
      filter_upwards [hFourth] with n hn
      obtain ⟨hI,h₁⟩ := integrable_sq_and_integral_sq_crossoverBulkCompactTraceLag_sub_le
        (μ n) (X n) (Y n) (hX n) (hY n) hn.1 hn.2.1 (d n)
      simp only [sub_zero]
      refine ⟨hI,h₁.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hn.2.2 (by positivity))

end NHBandPoisson
