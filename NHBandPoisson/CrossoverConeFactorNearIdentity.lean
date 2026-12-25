module

public import NHBandPoisson.CrossoverConeCoupledReadoutMoments

/-! The actual clipped factor is uniformly close to the identity for a
small clip radius. The isotropic factor is close on its Gaussian core. -/

public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "P[" k "]" => CrossoverPositiveCone k

section Elementwise

open scoped Matrix.Norms.Elementwise

private def crossoverConeEntrywiseMatrixNorm {k : ℕ} (A : M[k]) : ℝ := ‖A‖

private theorem continuous_crossoverConeMatrixFrobeniusNormSq (k : ℕ) :
    Continuous (crossoverConeMatrixFrobeniusNormSq (k := k)) := by
  change Continuous (fun A : M[k] ↦ crossoverConeMatrixFrobeniusNormSq A)
  simp_rw [crossoverConeMatrixFrobeniusNormSq_eq_sum]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_id.matrix_elem i j).norm.pow 2

private theorem crossoverConeEntrywiseMatrixNorm_le_sqrt_frobeniusSq {k : ℕ} (A : M[k]) :
    crossoverConeEntrywiseMatrixNorm A ≤ √(crossoverConeMatrixFrobeniusNormSq A) := by
  unfold crossoverConeEntrywiseMatrixNorm
  rw [crossoverConeMatrixFrobeniusNormSq_eq_sum]
  apply (Matrix.norm_le_iff (Real.sqrt_nonneg _)).mpr
  intro i j
  have h₁ : ‖A i j‖^2 ≤ ∑ a, ‖A i a‖^2 :=
    Finset.single_le_sum (f := fun a ↦ ‖A i a‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ a, ‖A i a‖^2) ≤ ∑ b, ∑ a, ‖A b a‖^2 :=
    Finset.single_le_sum (f := fun b ↦ ∑ a, ‖A b a‖^2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h := Real.sqrt_le_sqrt (h₁.trans h₂)
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

private theorem exists_crossoverConeClippedEulerFactorReadout_near_identity_sq (k : ℕ) :
    ∃ r > 0, ∀ u : E[k+1],
      crossoverConeMatrixFrobeniusNormSq (crossoverConeClippedEulerFactorReadout k r u-1) ≤ (1/4:ℝ)^2 := by
  let A (u : E[k+1]) := crossoverCholeskyGaussianIncrement (WithLp.ofLp u)
  let f (u : E[k+1]) := crossoverConeMatrixFrobeniusNormSq (A u-1)
  let J := GinibreHermitianComponent (k+1)
  have hP : Continuous (ginibreHermitianTangentOfComponents (k := k+1)) := by
    apply Continuous.prodMk
    · exact continuous_pi (fun i ↦ continuous_apply (show J from Sum.inl i))
    · apply continuous_pi
      intro p
      let a (x : J → ℝ) := x (.inr (.inl p))/Real.sqrt 2
      let b (x : J → ℝ) := x (.inr (.inr p))/Real.sqrt 2
      have ha : Continuous a := (continuous_apply _).div_const _
      have hb : Continuous b := (continuous_apply _).div_const _
      change Continuous (fun x ↦ (⟨a x,b x⟩:ℂ))
      have h : (fun x ↦ (⟨a x,b x⟩:ℂ)) = (fun x ↦ (a x:ℂ)+Complex.I*(b x:ℂ)) := by
        funext x
        apply Complex.ext <;> simp
      rw [h]
      exact (Complex.continuous_ofReal.comp ha).add (continuous_const.mul (Complex.continuous_ofReal.comp hb))
  have hA : Continuous A := continuous_ginibreFrameTriangular_allRanks.comp
    (hP.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).continuous)
  have hA₀ : A 0 = 1 := by
    change ginibreFrameTriangular (ginibreHermitianTangentOfComponents (0 : GinibreHermitianComponent (k+1) → ℝ)) = _
    have h : ginibreHermitianTangentOfComponents (0 : GinibreHermitianComponent (k+1) → ℝ) = 0 := by
      apply Prod.ext
      · rfl
      · funext p
        apply Complex.ext <;> simp [ginibreHermitianTangentOfComponents]
    rw [h,ginibreFrameTriangular_zero]
  have hf : Continuous f := (continuous_crossoverConeMatrixFrobeniusNormSq (k+1)).comp
    (hA.sub continuous_const)
  have hf₀ : f 0 = 0 := by
    unfold f
    rw [hA₀,sub_self,crossoverConeMatrixFrobeniusNormSq_eq_sum]
    simp
  have hT : Tendsto f (𝓝 0) (𝓝 0) := hf₀ ▸ (hf.tendsto 0)
  have hn := hT.eventually_lt_const (by norm_num : (0:ℝ) < (1/4:ℝ)^2)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r/2,half_pos hr,fun u ↦ ?_⟩
  unfold crossoverConeClippedEulerFactorReadout
  by_cases hu : ‖u‖ ≤ r/2
  · rw [ite_eq_left hu]
    have hu' : u ∈ Metric.ball (0:E[k+1]) r := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith only [hu,hr]
    exact (show f u < (1/4:ℝ)^2 from hR hu').le
  · rw [ite_eq_right hu,sub_self,crossoverConeMatrixFrobeniusNormSq_eq_sum]
    simp

private theorem exists_crossoverConePositiveCholeskyFactor_near_identity_sq (k : ℕ) :
    ∃ r > 0, ∀ Q : P[k+1], crossoverConeEntrywiseMatrixNorm (Q.val-1) < r →
      crossoverConeMatrixFrobeniusNormSq (crossoverPositiveConeCholeskyFactor k Q-1) ≤ (1/4:ℝ)^2 := by
  let Q₀ := crossoverConeDiagonalState (0 : Fin (k+1) → ℝ)
  let A := crossoverPositiveConeCholeskyFactor k
  let f (Q : P[k+1]) := crossoverConeMatrixFrobeniusNormSq (A Q-1)
  have hA : Continuous A := continuous_crossoverPositiveConeCholeskyFactor k
  have hA₀ : A Q₀=1 := by
    unfold A Q₀
    rw [crossoverPositiveConeCholeskyFactor_diagonalState]
    simp only [Pi.zero_apply,zero_div,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hQ₀ : Q₀.val=1 := by
    change Matrix.diagonal (fun i : Fin (k+1) ↦ (Real.exp ((0 : Fin (k+1) → ℝ) i) : ℂ)) = 1
    simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,Matrix.diagonal_one]
  have hf : Continuous f := (continuous_crossoverConeMatrixFrobeniusNormSq (k+1)).comp
    (hA.sub continuous_const)
  have hf₀ : f Q₀ = 0 := by
    unfold f
    rw [hA₀,sub_self,crossoverConeMatrixFrobeniusNormSq_eq_sum]
    simp
  have hT : Tendsto f (𝓝 Q₀) (𝓝 0) := hf₀ ▸ (hf.tendsto Q₀)
  have hNear := hT.eventually_lt_const (by norm_num : (0:ℝ) < (1/4:ℝ)^2)
  obtain ⟨U,hU,hS⟩ := (mem_nhds_induced Subtype.val Q₀ {Q | f Q < (1/4:ℝ)^2}).mp hNear
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,fun Q hQ ↦ ?_⟩
  have hQr : Q.val ∈ Metric.ball Q₀.val r := by
    rw [Metric.mem_ball,dist_eq_norm,hQ₀]
    exact hQ
  exact (show f Q < (1/4:ℝ)^2 from hS (hR hQr)).le

end Elementwise

section Frobenius

open scoped Matrix.Norms.Frobenius

theorem exists_norm_crossoverConeClippedEulerFactorReadout_near_identity (k : ℕ) :
    ∃ r > 0, ∀ u : E[k+1], ‖crossoverConeClippedEulerFactorReadout k r u-1‖ ≤ 1/4 := by
  obtain ⟨r,hr,hQ⟩ := exists_crossoverConeClippedEulerFactorReadout_near_identity_sq k
  refine ⟨r,hr,fun u ↦ ?_⟩
  have hm := Real.sqrt_le_sqrt (hQ u)
  change √(‖crossoverConeClippedEulerFactorReadout k r u-1‖^2) ≤ √((1/4:ℝ)^2) at hm
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)] using hm

theorem exists_norm_crossoverConeIsotropicEulerFactorReadout_near_identity (k : ℕ) :
    ∃ r > 0, ∀ {t : ℝ} (ht : 0 < t), t ≤ r^2 → ∀ u : E[k+1],
      Real.sqrt t*‖u‖ ≤ r → ‖crossoverConeIsotropicEulerFactorReadout k ht u-1‖ ≤ 1/4 := by
  obtain ⟨ε,hε,hQ⟩ := exists_crossoverConePositiveCholeskyFactor_near_identity_sq k
  let C : ℝ := (((k+1:ℕ):ℝ)/4)*‖(1:M[k+1])‖
  have hC : 0 ≤ C := by unfold C; positivity
  let r := min 1 (ε/(2*(1+1/4+C)))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨r,hr,?_⟩
  intro t ht hT u hu
  let H := crossoverConeEulerHermitianReadout k u
  let Q : P[k+1] := ⟨crossoverConeIsotropicGaussianStep t H,posDef_crossoverConeIsotropicGaussianStep k H ht⟩
  let A := crossoverConeIsotropicEulerFactorReadout k ht u
  have h₁ : ‖Q.val-1‖ ≤ Real.sqrt t*‖u‖ + t*(‖u‖^2/4+C) := by
    have hQ' : Q.val-1 = (crossoverConeGramReadout A-1-Real.sqrt t • H)+Real.sqrt t • H := by
      change crossoverConeIsotropicGaussianStep t H-1 = _
      rw [crossoverConeIsotropicEulerFactorReadout_gram,sub_add_cancel]
    rw [hQ']
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg t),frobenius_norm_crossoverConeEulerHermitianReadout,add_comm]
    exact add_le_add le_rfl (frobenius_norm_crossoverConeIsotropicEulerFactorReadout_gram_sub_tangent_le k ht u)
  have h₂ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg u)) hu 2
  rw [mul_pow,Real.sq_sqrt ht.le] at h₂
  have h₃ : ‖Q.val-1‖ ≤ r+r^2*(1/4+C) := by
    apply h₁.trans
    have h := mul_le_mul_of_nonneg_right hT hC
    nlinarith only [hu,h₂,h]
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hr₂ : r*(2*(1+1/4+C)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₄ : r+r^2*(1/4+C) ≤ ε/2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr₁ hr.le)
      (show 0 ≤ (1/4:ℝ)+C by positivity)
    nlinarith only [h,hr₂]
  have hLip := crossoverConeEntrywiseMatrixNorm_le_sqrt_frobeniusSq (Q.val-1)
  change crossoverConeEntrywiseMatrixNorm (Q.val-1) ≤ √(‖Q.val-1‖^2) at hLip
  rw [Real.sqrt_sq (norm_nonneg _)] at hLip
  have hQb := hQ Q ((hLip.trans (h₃.trans h₄)).trans_lt (by linarith))
  have hM := Real.sqrt_le_sqrt hQb
  change √(‖A-1‖^2) ≤ √((1/4:ℝ)^2) at hM
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4)] using hM

end Frobenius

end NHBandPoisson
