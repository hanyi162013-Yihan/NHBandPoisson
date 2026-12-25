module

public import NHBandPoisson.CrossoverPhysicalBorderComparison
public import NHBandPoisson.CrossoverPhysicalIdealKernel
public import NHBandPoisson.CrossoverPhysicalCausalKernelError

/-! The ambient Hilbert–Schmidt error is the sum of contributions
from the physical cut exceptions, the inverse replacement and the flat response. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

theorem ginibreComplexFrobeniusSq_right_mul_bound (A B : M) :
    HS (A*B)≤‖B‖^2*HS A := by
  rw [← ginibreComplexFrobeniusSq_adj (A*B),Matrix.conjTranspose_mul]
  simpa only [Matrix.l2_opNorm_conjTranspose,ginibreComplexFrobeniusSq_adj] using
    ginibreComplexFrobeniusSq_mul_le Bᴴ Aᴴ

theorem ginibreComplexFrobeniusSq_similarity_bound (P A : M) :
    HS (P⁻¹*A*P)≤‖P‖^2*‖P⁻¹‖^2*HS A := by
  refine (ginibreComplexFrobeniusSq_right_mul_bound _ P).trans ?_
  exact (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_mul_le P⁻¹ A) (sq_nonneg ‖P‖)
    ).trans_eq (by ring)

theorem ginibreComplexFrobeniusSq_crossoverAmbientResponse_error
    (P G F E C S : M) :
    HS (P⁻¹*(G⁻¹*E)*P-P⁻¹*(S*C)*P)≤
      4*(‖P‖^2*‖P⁻¹‖^2)*
        (‖G⁻¹‖^2*HS (E-C)+‖G⁻¹-F⁻¹‖^2*HS C+HS (F⁻¹*C-S*C)) := by
  let A := G⁻¹*(E-C)
  let B := (G⁻¹-F⁻¹)*C
  let D := F⁻¹*C-S*C
  have hAdd : G⁻¹*E-S*C=A+B+D := by
    simp only [A,B,D,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [← Matrix.sub_mul,← Matrix.mul_sub,hAdd]
  refine (ginibreComplexFrobeniusSq_similarity_bound P _).trans ?_
  have h₁ : HS (A+B+D)≤4*(HS A+HS B+HS D) := by
    have h := ginibreComplexFrobeniusSq_add_le (A+B) D
    have h' := ginibreComplexFrobeniusSq_add_le A B
    linarith only [h,h',ginibreComplexFrobeniusSq_nonneg D]
  have h₂ : HS A≤‖G⁻¹‖^2*HS (E-C) := ginibreComplexFrobeniusSq_mul_le _ _
  have h₃ : HS B≤‖G⁻¹-F⁻¹‖^2*HS C := ginibreComplexFrobeniusSq_mul_le _ _
  calc
    _ ≤ (‖P‖^2*‖P⁻¹‖^2)*(4*(‖G⁻¹‖^2*HS (E-C)+‖G⁻¹-F⁻¹‖^2*HS C+HS D)) := by
      exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add h₂ h₃) _) (by norm_num))) (by positivity)
    _ = _ := by unfold D; ring

theorem tendsto_crossoverAmbientResponse_error
    {I : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,DecidableEq (I n)]
    (P G F E C S : ∀ n,Matrix (I n) (I n) ℂ) {B : ℝ} (hB : 0≤B)
    (hP : ∀ᶠ n in atTop,‖P n‖≤B ∧ ‖(P n)⁻¹‖≤B)
    (hG : ∀ᶠ n in atTop,‖(G n)⁻¹‖≤B)
    (hC : ∀ᶠ n in atTop,HS (C n)≤B)
    (hE : Tendsto (fun n ↦ HS (E n-C n)) atTop (𝓝 0))
    (hF : Tendsto (fun n ↦ ‖(G n)⁻¹-(F n)⁻¹‖) atTop (𝓝 0))
    (hZero : Tendsto (fun n ↦ HS ((F n)⁻¹*C n-S n*C n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ HS ((P n)⁻¹*((G n)⁻¹*E n)*P n-(P n)⁻¹*(S n*C n)*P n)) atTop (𝓝 0) := by
  let e n := 4*(B^2*B^2)*(B^2*HS (E n-C n)+‖(G n)⁻¹-(F n)⁻¹‖^2*B+
    HS ((F n)⁻¹*C n-S n*C n))
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (((hE.const_mul (B^2)).add ((hF.pow 2).mul_const B)).add hZero).const_mul (4*(B^2*B^2))
    simpa only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero] using h
  apply squeeze_zero' (.of_forall fun _ ↦ ginibreComplexFrobeniusSq_nonneg _) ?_ he
  filter_upwards [hP,hG,hC] with n hp hg hc
  refine (ginibreComplexFrobeniusSq_crossoverAmbientResponse_error (P n) (G n) (F n) (E n) (C n) (S n)).trans ?_
  dsimp only [e]
  have hE₀ := ginibreComplexFrobeniusSq_nonneg (E n-C n)
  have hC₀ := ginibreComplexFrobeniusSq_nonneg (C n)
  have hZ₀ := ginibreComplexFrobeniusSq_nonneg ((F n)⁻¹*C n-S n*C n)
  gcongr <;> first | exact hp.1 | exact hp.2 | exact hg | exact hc

end NHBandPoisson
