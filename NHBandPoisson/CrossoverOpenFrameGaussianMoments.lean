module

public import NHBandPoisson.CrossoverOpenFrameGaussianLaw
public import NHBandPoisson.CrossoverCriticalGreedyMoments

/-! The surviving open chains have uniform disjoint transfer and greedy
count moments under any bounded scalar site covariance, including one
that vanishes at the deleted sites. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Kronecker Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {L k : ℕ}
local notation "J" => Fin L
local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" L "," U "]" => EuclideanSpace ℝ (Fin L × U)

theorem crossoverOpenFrameDisjointTransferLog_rankZero (j : ℕ)
    (x : J → HermitianMatrixCoordinates 0) : crossoverOpenFrameDisjointTransferLog j x = 0 := by
  unfold crossoverOpenFrameDisjointTransferLog ginibreDisjointIntervalSumMaximum
  refine Finset.sup'_eq_of_forall _ _ (fun s _ => ?_)
  have hSize (A : Matrix (Fin 0) (Fin 0) ℂ) : ginibreMatrixTransferSize A = 1 := by
    have hA : A = 0 := Subsingleton.elim _ _
    simp [ginibreMatrixTransferSize,hA]
  simp only [crossoverOpenFrameIntervalTransferLog,ginibreFrameIntervalTransferLog,
    hSize,Real.log_one,Finset.sum_const_zero]

set_option maxHeartbeats 2300000 in
theorem exists_lintegral_exp_crossoverOpenFrameGaussianTransfer_le (k : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {L : ℕ}, 0 < L → ∀ {v : ℝ≥0}, 0 < v →
      ∀ {S : Matrix (Fin L) (Fin L) ℝ}, S.PosSemidef → ((v:ℝ) • 1-S).PosSemidef →
      ∀ (j : ℕ) {t : ℝ}, 0 ≤ t →
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × K[k]))
        (S ⊗ₖ (1 : Matrix K[k] K[k] ℝ))
      (∫⁻ x, ENNReal.ofReal (Real.exp (t*crossoverOpenFrameDisjointTransferLog j
        (crossoverOpenFrameGaussianField x))) ∂μ) ≤
        ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt (L*(v:ℝ))+B*t^2*(L*(v:ℝ)))) := by
  induction k with
  | zero =>
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro L hL v hv S hS hV j t ht μ
    simp only [crossoverOpenFrameDisjointTransferLog_rankZero,mul_zero,Real.exp_zero,
      ENNReal.ofReal_one,lintegral_const,measure_univ,mul_one,one_mul]
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  | succ k ih =>
    obtain ⟨A,B,hA,hB,H⟩ := ih
    obtain ⟨C,D,hC,hD,Hstep⟩ := exists_lintegral_exp_crossoverOpenFrameGaussian_rank_step_le k
    refine ⟨2*A+C,4*B+D,by positivity,by positivity,?_⟩
    intro L hL v hv S hS hV j t ht μ
    let w := (L:ℝ)*(v:ℝ)
    let ν := multivariateGaussian (0:E[L,K[k]]) (S ⊗ₖ (1:Matrix K[k] K[k] ℝ))
    let r := ENNReal.ofReal (Real.exp (C*t*j*Real.sqrt w+D*t^2*w))
    let g (y : E[L,K[k]]) := ENNReal.ofReal (Real.exp ((2*t)*crossoverOpenFrameDisjointTransferLog j
      (crossoverOpenFrameGaussianField y)))
    let f (x : Fin L → HermitianMatrixCoordinates (k+1)) :=
      ENNReal.ofReal (Real.exp (t*crossoverOpenFrameDisjointTransferLog j x))
    have hf : Measurable f := (Real.measurable_exp.comp
      ((measurable_crossoverOpenFrameDisjointTransferLog j).const_mul t)).ennreal_ofReal
    have hg : Measurable g := (Real.measurable_exp.comp
      (((measurable_crossoverOpenFrameDisjointTransferLog j).comp
        measurable_crossoverOpenFrameGaussianField).const_mul (2*t))).ennreal_ofReal
    have hScale : (1/Real.sqrt 2)^2 ≤ (1:ℝ) := by
      rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨hd,hdV⟩ := crossoverGaussianSiteTensor_scaled_bounds (U:=Fin 1)
      hS hV v.coe_nonneg (by norm_num : (1/2:ℝ)^2≤1)
    obtain ⟨hz,hzV⟩ := crossoverGaussianSiteTensor_scaled_bounds (U:=Fin k × Fin 2)
      hS hV v.coe_nonneg hScale
    change (∫⁻ x, f (crossoverOpenFrameGaussianField x) ∂μ) ≤ _
    rw [lintegral_crossoverOpenFrameGaussian_succ hS hf]
    calc
      _ ≤ ∫⁻ y, g y*r ∂ν := by
        apply lintegral_mono
        intro y
        refine (Hstep hL hv hd hdV hz hzV (crossoverOpenFrameGaussianField y) j ht).trans_eq ?_
        change _ = g y*r
        unfold g r
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        congr 2
        unfold w
        ring
      _ = (∫⁻ y, g y ∂ν)*r := lintegral_mul_const _ hg
      _ ≤ ENNReal.ofReal (Real.exp (A*(2*t)*j*Real.sqrt w+B*(2*t)^2*w))*r :=
        mul_le_mul' (H hL hv hS hV j (by positivity)) le_rfl
      _ = _ := by
        unfold r
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
        congr 2
        unfold w
        ring

def crossoverOpenFrameGreedyIntervalCount (τ : ℝ) (x : J → HermitianMatrixCoordinates k) : ℕ :=
  ginibreGreedyIntervalCount (crossoverOpenFrameIntervalTransferLog x) τ

theorem measurable_crossoverOpenFrameGreedyIntervalCount (τ : ℝ) :
    Measurable (crossoverOpenFrameGreedyIntervalCount (L:=L) (k:=k) τ) :=
  measurable_ginibreGreedyIntervalCount measurable_crossoverOpenFrameIntervalTransferLog τ

theorem exists_lintegral_exp_crossoverOpenFrameGaussianGreedyCount_le
    (k : ℕ) {b : ℝ} (_hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ p : ℝ, 0 ≤ p → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {L : ℕ}, 0 < L → ∀ {v : ℝ≥0}, 0 < v → (L:ℝ)*(v:ℝ) ≤ b →
      ∀ {S : Matrix (Fin L) (Fin L) ℝ}, S.PosSemidef → ((v:ℝ) • 1-S).PosSemidef →
      let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin L × K[k]))
        (S ⊗ₖ (1 : Matrix K[k] K[k] ℝ))
      (∫⁻ x, ENNReal.ofReal (Real.exp (p*(crossoverOpenFrameGreedyIntervalCount τ
        (crossoverOpenFrameGaussianField x):ℝ))) ∂μ) ≤ C := by
  obtain ⟨A,B,hA,hB,H⟩ := exists_lintegral_exp_crossoverOpenFrameGaussianTransfer_le k
  let τ := A*Real.sqrt b+1
  refine ⟨τ,by unfold τ; positivity,?_⟩
  intro p hp
  let t := p+1
  let D := ENNReal.ofReal (Real.exp (B*t^2*b))
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨C,hC,HC⟩ := exists_lintegral_exp_count_le_of_exp_tail p
    (C:=D) ENNReal.ofReal_ne_top
  refine ⟨C,hC,?_⟩
  intro L hL v hv hvb S hS hV μ
  let N (x : E[L,K[k]]) := crossoverOpenFrameGreedyIntervalCount τ (crossoverOpenFrameGaussianField x)
  have hN : Measurable N := (measurable_crossoverOpenFrameGreedyIntervalCount τ).comp
    measurable_crossoverOpenFrameGaussianField
  apply HC μ (by exact measure_univ.le) N hN
  intro j
  let G (x : E[L,K[k]]) := crossoverOpenFrameDisjointTransferLog j (crossoverOpenFrameGaussianField x)
  have hG : Measurable G := (measurable_crossoverOpenFrameDisjointTransferLog j).comp
    measurable_crossoverOpenFrameGaussianField
  have hSub : {x | j<N x} ⊆ {x | (j:ℝ)*τ ≤ G x} := fun x hx =>
    ginibreGreedyIntervalCount_gt_imp_logMaximum
      (crossoverOpenFrameIntervalTransferLog (crossoverOpenFrameGaussianField x)) τ j hx
  have hM := H hL hv hS hV j ht
  refine (measure_mono hSub).trans ((ginibreMeasure_ge_of_lintegral_exp_le μ hG ht
    (C:=1) (by simpa only [one_mul] using hM)).trans ?_)
  rw [one_mul]
  unfold D
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvb)
    (show 0 ≤ A*t*(j:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hvb (mul_nonneg hB.le (sq_nonneg t))
  change A*t*(j:ℝ)*Real.sqrt (L*(v:ℝ))+B*t^2*(L*(v:ℝ))-t*((j:ℝ)*τ) ≤
    B*t^2*b+(-(p+1))*(j:ℝ)
  dsimp only [τ,t] at *
  linarith only [h₁,h₂,show (p+1)*((j:ℝ)*(A*Real.sqrt b+1))=
    A*(p+1)*(j:ℝ)*Real.sqrt b+(p+1)*j by ring]

end NHBandPoisson
