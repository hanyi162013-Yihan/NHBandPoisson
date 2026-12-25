module

public import NHBandPoisson.CrossoverPhysicalBorderComparison

/-! Incoming normal errors are multiplied by uniformly bounded factors
before entering the bordered determinant. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator BigOperators Topology

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]
local notation "M" => Matrix I I ℂ
local notation "A" => Matrix I N ℂ

def crossoverRectangularFrobeniusSq (V : A) : ℝ :=
  ∑ j,∑ i,‖V i j‖^2

theorem crossoverRectangularFrobeniusSq_nonneg (V : A) :
    0≤crossoverRectangularFrobeniusSq V :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem crossoverRectangularFrobeniusSq_mul_left_le [DecidableEq I] (B : M) (V : A) :
    crossoverRectangularFrobeniusSq (B*V)≤‖B‖^2*crossoverRectangularFrobeniusSq V := by
  unfold crossoverRectangularFrobeniusSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (V.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec B x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

omit [DecidableEq N] in
theorem crossoverRectangularFrobeniusSq_adjoint (V : A) :
    crossoverRectangularFrobeniusSq Vᴴ=crossoverRectangularFrobeniusSq V := by
  simp only [crossoverRectangularFrobeniusSq,Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem crossoverRectangularFrobeniusSq_mul_right_le [DecidableEq I] (V : A) (B : Matrix N N ℂ) :
    crossoverRectangularFrobeniusSq (V*B)≤‖B‖^2*crossoverRectangularFrobeniusSq V := by
  have h := crossoverRectangularFrobeniusSq_mul_left_le Bᴴ Vᴴ
  rw [← Matrix.conjTranspose_mul,crossoverRectangularFrobeniusSq_adjoint,
    Matrix.l2_opNorm_conjTranspose,crossoverRectangularFrobeniusSq_adjoint] at h
  exact h

theorem crossoverRectangularFrobeniusSq_add_le (X Y : A) :
    crossoverRectangularFrobeniusSq (X+Y)≤2*(crossoverRectangularFrobeniusSq X+
      crossoverRectangularFrobeniusSq Y) := by
  simp only [crossoverRectangularFrobeniusSq,Matrix.add_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X i j) (Y i j)) 2
    nlinarith only [h,sq_nonneg (‖X i j‖-‖Y i j‖)]

theorem crossoverRectangularFrobeniusSq_crossoverIncomingResponse_error [DecidableEq I]
    (P G F S : M) (V : A) (T : Matrix N N ℂ) :
    crossoverRectangularFrobeniusSq (P⁻¹*(G⁻¹*V)*T-P⁻¹*(S*V)*T)≤
      2*(‖P⁻¹‖^2*‖T‖^2)*(‖G⁻¹-F⁻¹‖^2*crossoverRectangularFrobeniusSq V+
        crossoverRectangularFrobeniusSq (F⁻¹*V-S*V)) := by
  let V₀ := (G⁻¹-F⁻¹)*V
  let B := F⁻¹*V-S*V
  have hSum : G⁻¹*V-S*V=V₀+B := by
    simp only [V₀,B,Matrix.sub_mul]
    abel
  rw [← Matrix.sub_mul,← Matrix.mul_sub,hSum]
  refine (crossoverRectangularFrobeniusSq_mul_right_le _ T).trans ?_
  have h₁ := crossoverRectangularFrobeniusSq_mul_left_le P⁻¹ (V₀+B)
  have h₂ := crossoverRectangularFrobeniusSq_add_le V₀ B
  have h₃ : crossoverRectangularFrobeniusSq V₀≤‖G⁻¹-F⁻¹‖^2*crossoverRectangularFrobeniusSq V :=
    crossoverRectangularFrobeniusSq_mul_left_le _ _
  calc
    _ ≤ ‖T‖^2*(‖P⁻¹‖^2*(2*(‖G⁻¹-F⁻¹‖^2*crossoverRectangularFrobeniusSq V+
          crossoverRectangularFrobeniusSq B))) := by
      exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₃ _) (by norm_num)))
        (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by unfold B; ring

theorem tendsto_crossoverIncomingResponse_error
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (P G F S : ∀ n,Matrix (I n) (I n) ℂ) (V : ∀ n,Matrix (I n) N ℂ)
    (T : ℕ→Matrix N N ℂ) {B : ℝ} (hB : 0≤B)
    (hP : ∀ᶠ n in atTop,‖(P n)⁻¹‖≤B ∧ ‖T n‖≤B)
    (hV : ∀ᶠ n in atTop,crossoverRectangularFrobeniusSq (V n)≤B)
    (hF : Tendsto (fun n ↦ ‖(G n)⁻¹-(F n)⁻¹‖) atTop (𝓝 0))
    (hZero : Tendsto (fun n ↦ crossoverRectangularFrobeniusSq
        ((F n)⁻¹*V n-S n*V n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ crossoverRectangularFrobeniusSq
      ((P n)⁻¹*((G n)⁻¹*V n)*T n-(P n)⁻¹*(S n*V n)*T n)) atTop (𝓝 0) := by
  let e n := 2*(B^2*B^2)*(‖(G n)⁻¹-(F n)⁻¹‖^2*B+
    crossoverRectangularFrobeniusSq ((F n)⁻¹*V n-S n*V n))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] using
      ((((hF.pow 2).mul_const B).add hZero).const_mul (2*(B^2*B^2)))
  apply squeeze_zero' (.of_forall fun _ ↦ crossoverRectangularFrobeniusSq_nonneg _) ?_ he
  filter_upwards [hP,hV] with n hp hv
  refine (crossoverRectangularFrobeniusSq_crossoverIncomingResponse_error
    (P n) (G n) (F n) (S n) (V n) (T n)).trans ?_
  dsimp only [e]
  have hV₀ := crossoverRectangularFrobeniusSq_nonneg (V n)
  have hZ₀ := crossoverRectangularFrobeniusSq_nonneg ((F n)⁻¹*V n-S n*V n)
  gcongr <;> first | exact hp.1 | exact hp.2 | exact hv

end NHBandPoisson
