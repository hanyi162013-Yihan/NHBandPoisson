module

public import NHBandPoisson.CrossoverConeActualEulerInversePathBound
public import NHBandPoisson.CrossoverConeActualEulerRescaling

/-! A single path norm controls the inverse prefix and its normalized
terminal coordinates in the fourth-moment induction. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "E[" k "]" => EuclideanSpace ℝ (GinibreHermitianComponent k)
local notation "R[" k "]" => EuclideanSpace ℝ (Fin k × Fin 2)
local notation "V[" k "]" => C(unitInterval,R[k])
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1] × Y[k]

def crossoverCholeskyMomentEnvelope (k : ℕ) (p : Z[k]) : ℝ :=
  1 + ‖crossoverCholeskyInverseWeightPath (k+1) p.1‖ + ‖crossoverCholeskyEulerCoordinates k p.2‖

theorem continuous_crossoverCholeskyMomentEnvelope (k : ℕ) :
    Continuous (crossoverCholeskyMomentEnvelope k) :=
  (continuous_const.add ((continuous_crossoverCholeskyInverseWeightPath (k+1)).comp continuous_fst).norm).add
    (((continuous_crossoverCholeskyEulerCoordinates k).comp continuous_snd).norm)

theorem one_le_crossoverCholeskyMomentEnvelope (k : ℕ) (p : Z[k]) :
    1 ≤ crossoverCholeskyMomentEnvelope k p := by
  unfold crossoverCholeskyMomentEnvelope
  linarith only [norm_nonneg (crossoverCholeskyInverseWeightPath (k+1) p.1),
    norm_nonneg (crossoverCholeskyEulerCoordinates k p.2)]

private theorem norm_sq_crossoverCholeskyEulerCoordinates_succ (k : ℕ) (y : Y[k])
    (b : ℝ) (z : R[k+1]) :
    ‖crossoverCholeskyEulerCoordinates (k+1) (y,(b,z))‖ ^ 2 =
      ‖crossoverCholeskyEulerCoordinates k y‖ ^ 2 + 4 * b ^ 2 + 2 * ‖z‖ ^ 2 := by
  let e := (crossoverFrameComponentSplit (k+1)).symm
  let f (d : GinibreHermitianComponent (k+2)) :=
    ‖crossoverCholeskyEulerCoordinates (k+1) (y,(b,z)) d‖ ^ 2
  simp only [PiLp.norm_sq_eq_of_L2]
  change (∑ d, f d) = _
  rw [← e.sum_comp f]
  simp only [f,e,crossoverCholeskyEulerCoordinates_succ,Fintype.sum_sum_type,Fintype.sum_unique]
  simp_rw [norm_mul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Finset.mul_sum]
  ring

private theorem norm_crossoverCholeskyEulerCoordinates_extend_le (k : ℕ) (y : Y[k])
    (b : P) (z : V[k+1]) :
    ‖crossoverCholeskyEulerCoordinates (k+1) (y,(b 1,z 1))‖ ≤
      ‖crossoverCholeskyEulerCoordinates k y‖ + 2 * ‖b‖ + 2 * ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_crossoverCholeskyEulerCoordinates_succ]
  have hB : |b 1| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm 1
  have hB₂ := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [sq_abs] at hB₂
  have hZ₂ := pow_le_pow_left₀ (norm_nonneg _) (z.norm_coe_le_norm 1) 2
  calc
    _ ≤ ‖crossoverCholeskyEulerCoordinates k y‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
      nlinarith only [hB₂,hZ₂,sq_nonneg ‖z‖]
    _ ≤ _ := by
      have h₁ := mul_nonneg (norm_nonneg (crossoverCholeskyEulerCoordinates k y)) (norm_nonneg b)
      have h₂ := mul_nonneg (norm_nonneg (crossoverCholeskyEulerCoordinates k y)) (norm_nonneg z)
      have h₃ := mul_nonneg (norm_nonneg b) (norm_nonneg z)
      nlinarith only [h₁,h₂,h₃]

theorem crossoverCholeskyMomentEnvelope_rank_one_le {s : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ 1) (b : P) :
    crossoverCholeskyMomentEnvelope 0
      ((crossoverRankOneLogVector (s • b),crossoverRankOnePositivePath (s • b)),b 1) ≤
      4 * Real.exp ‖b‖ := by
  let x : X[1] := (crossoverRankOneLogVector (s • b),crossoverRankOnePositivePath (s • b))
  have hI : ‖crossoverCholeskyInverseWeightPath 1 x‖ ≤ Real.exp ‖b‖ := by
    apply (ContinuousMap.norm_le _ (Real.exp_nonneg _)).mpr
    intro t
    apply (Matrix.norm_le_iff (Real.exp_nonneg _)).mpr
    intro i j
    have h : j = i := Subsingleton.elim _ _
    subst j
    change ‖crossoverTriangularShearWeight 1 ((x,(0:P)),t) i i‖ ≤ _
    rw [(crossoverTriangularShearWeight_lower_and_diag 1 ((x,(0:P)),t)).2,
      ContinuousMap.zero_apply,zero_sub,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    change -(s * b t) ≤ ‖b‖
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_of_nonneg hs,← Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (b.norm_coe_le_norm t)
  have hY : ‖crossoverCholeskyEulerCoordinates 0 (b 1)‖ ≤ 2 * ‖b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Fintype.sum_eq_single (.inl 0) (fun d hd ↦ by
      exfalso
      apply hd
      rcases d with i | (i | i)
      · rw [@Subsingleton.elim (Fin 1) inferInstance i 0]
      all_goals
        have hi := i.2.property
        rw [@Subsingleton.elim (Fin 1) inferInstance i.2.val i.1] at hi
        exact (lt_irrefl _ hi).elim)]
    simp only [crossoverCholeskyEulerCoordinates_rank_one,norm_mul,
      Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using b.norm_coe_le_norm 1) 2)
      (by positivity)
  have hB : ‖b‖ ≤ Real.exp ‖b‖ := by linarith [Real.add_one_le_exp ‖b‖]
  have hE := Real.one_le_exp (norm_nonneg b)
  change 1 + ‖crossoverCholeskyInverseWeightPath 1 x‖ + ‖crossoverCholeskyEulerCoordinates 0 (b 1)‖ ≤ _
  linarith only [hI,hY,hB,hE]

theorem crossoverCholeskyMomentEnvelope_succ_le (k : ℕ) (p : Z[k]) (b : P) (z : V[k+1])
    {s : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ 1)
    (hp : ∀ t,crossoverPositiveShearPathWeight (k+1) (p.1,t) = p.1.2 t) :
    crossoverCholeskyMomentEnvelope (k+1)
      (crossoverQuadraticStateExtend (k+1) ((p.1,s • b),s • z),(p.2,(b 1,z 1))) ≤
      4 * Real.exp ‖b‖ * (crossoverCholeskyMomentEnvelope k p + ‖z‖) := by
  let Q := Real.exp ‖b‖
  let A := crossoverCholeskyMomentEnvelope k p
  have hQ : 1 ≤ Q := Real.one_le_exp (norm_nonneg b)
  have hA : 1 ≤ A := one_le_crossoverCholeskyMomentEnvelope k p
  have hB : ‖b‖ ≤ Q := by unfold Q; linarith [Real.add_one_le_exp ‖b‖]
  have hScale {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (u : F) : ‖s • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  have hI := norm_crossoverCholeskyInverseWeightPath_extend_le (k+1) p.1 (s • b) (s • z) hp
  have hG : Real.exp ‖s • b‖ * (1 + 2 * ‖s • z‖) ≤ Q * (1 + 2 * ‖z‖) := by
    apply mul_le_mul (Real.exp_le_exp.mpr (hScale b)) _ (by positivity) (Real.exp_nonneg _)
    linarith only [hScale z]
  have hY := norm_crossoverCholeskyEulerCoordinates_extend_le k p.2 b z
  calc
    _ ≤ A + Q * (1 + 2 * ‖z‖) + 2 * ‖b‖ + 2 * ‖z‖ := by
      unfold A crossoverCholeskyMomentEnvelope
      linarith only [hI,hG,hY]
    _ ≤ Q * A + Q * (1 + 2 * ‖z‖) + 2 * Q + 2 * (Q * ‖z‖) := by
      have hQA : A ≤ Q * A := le_mul_of_one_le_left (by linarith) hQ
      have hQZ : ‖z‖ ≤ Q * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hQ
      linarith only [hQA,hQZ,hB]
    _ ≤ _ := by
      have hQA : Q ≤ Q * A := le_mul_of_one_le_right (by linarith) hA
      nlinarith only [hQA]

end NHBandPoisson
