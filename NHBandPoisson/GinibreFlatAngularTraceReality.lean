module

public import NHBandPoisson.GinibreFlatAugmentedInverse

/-! A constant diagonal gauge makes the flat operator real. The two
flat inverse coefficients used by the angular trace therefore contribute
only a phase when contracted against skew-Hermitian increments. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "S" => J ⊕ J
local notation "M" => Matrix S S ℂ

private theorem star_ginibreFlatEdgeTheta_entry (i j : J) :
    star (ginibreFlatEdgeTheta (l+1) i j)=ginibreFlatEdgeTheta (l+1) i j := by
  simp only [ginibreFlatEdgeTheta,Matrix.smul_apply,Matrix.sub_apply,Matrix.transpose_apply,
    ginibreForwardShiftComplex,Equiv.Perm.permMatrix,Matrix.of_apply,Matrix.one_apply,star_smul,star_sub]
  split_ifs <;> simp

private theorem star_ginibreFlatEdgeKernel_entry (i j : J) :
    star (ginibreFlatEdgeKernel (l+1) i j)=ginibreFlatEdgeKernel (l+1) i j := by
  simp only [ginibreFlatEdgeKernel,ginibreCycleAveragingComplex,Matrix.smul_apply,Matrix.add_apply,
    Matrix.transpose_apply,ginibreForwardShiftComplex,Equiv.Perm.permMatrix,Matrix.of_apply,
    Matrix.one_apply,star_smul,star_add]
  split_ifs <;> norm_num

set_option maxHeartbeats 5600000 in
theorem star_ginibreFlatAugmentedInverse_angular_entries (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    (∀ i j : J, star (G⁻¹ (.inr i) (.inr j))=G⁻¹ (.inr i) (.inr j)) ∧
      (∀ i j : J, star (G⁻¹ (.inl i) (.inr j)*(-star a))=G⁻¹ (.inl i) (.inr j)*(-star a)) := by
  classical
  intro G
  let w : ℂ := if a=0 then 1 else a
  have hw : w≠0 := by unfold w; split_ifs <;> simp_all
  let d : S → ℂ := Sum.elim (fun _ ↦ w) (fun _ ↦ 1)
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  let P := E*G*D
  let N := E*G⁻¹*D
  let conj : M →+* M := (starRingEnd ℂ).mapMatrix
  have hW : star (w⁻¹*a)=w⁻¹*a := by
    unfold w
    by_cases h : a=0 <;> simp [h]
  have hQ : star (-star a*w)= -star a*w := by
    unfold w
    by_cases h : a=0
    · simp [h]
    · rw [ite_eq_right h,neg_mul,mul_comm (star a),Complex.star_def,Complex.mul_conj]
      simp
  have hDiag (i : S) : d i≠0 := by cases i <;> simp [d,hw]
  have hDE : D*E=1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hDiag _),Matrix.diagonal_one]
  have hED : E*D=1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hDiag _),Matrix.diagonal_one]
  have hPN : P*N=1 := by
    calc
      P*N=E*G*(D*E)*G⁻¹*D := by unfold P N; noncomm_ring
      _=1 := by rw [hDE,Matrix.mul_one,Matrix.mul_assoc E G G⁻¹,Matrix.mul_nonsing_inv _ hG,Matrix.mul_one,hED]
  have hP : conj P=P := by
    ext (i|i) (j|j) <;>
      change star (P _ _)=P _ _
    all_goals
      unfold P D E
      rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
      simp only [G,ginibreFlatAugmentedSiteEdge,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,d,Sum.elim_inl,Sum.elim_inr,inv_one,
        one_mul,mul_one,Matrix.smul_apply,Matrix.conjTranspose_apply,smul_eq_mul]
    · rw [mul_right_comm (w⁻¹),inv_mul_cancel₀ hw,one_mul]
      simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
      simp [Matrix.one_apply]
    · rw [← mul_assoc,star_mul,hW,star_ginibreFlatEdgeTheta_entry]
      exact mul_comm _ _
    · rw [mul_right_comm (-(star a)),star_mul,hQ,star_star,star_ginibreFlatEdgeTheta_entry]
      exact mul_comm _ _
    · exact star_ginibreFlatEdgeKernel_entry i j
  have hN : conj N=N := by
    have h := congrArg conj hPN
    rw [map_mul,hP,map_one] at h
    exact (Matrix.inv_eq_right_inv h).symm.trans (Matrix.inv_eq_right_inv hPN)
  have hGInv : D*N*E=G⁻¹ := by
    unfold N
    rw [← Matrix.mul_assoc D,← Matrix.mul_assoc D,hDE,Matrix.one_mul,Matrix.mul_assoc,hDE,Matrix.mul_one]
  have hStarN (i j : S) : star (N i j)=N i j :=
    congrArg (fun A : M ↦ A i j) hN
  constructor
  · intro i j
    have hEq := congrArg (fun A : M ↦ A (.inr i) (.inr j)) hGInv
    simp only [D,E,Matrix.mul_diagonal,Matrix.diagonal_mul,d,Sum.elim_inr,inv_one,mul_one,one_mul] at hEq
    rw [← hEq,hStarN]
  · intro i j
    have hEq := congrArg (fun A : M ↦ A (.inl i) (.inr j)) hGInv
    simp only [D,E,Matrix.mul_diagonal,Matrix.diagonal_mul,d,Sum.elim_inl,Sum.elim_inr,inv_one,mul_one] at hEq
    rw [← hEq,show w*N (.inl i) (.inr j)*(-star a)=(-star a*w)*N (.inl i) (.inr j) by ring,
      star_mul,hQ,hStarN]
    exact mul_comm _ _

/-- The coefficient multiplying the sum of traces of the angular variations
in the three tensor terms with a nonconstant unitary factor. -/
def ginibreFlatAngularTraceCoefficient (l k : ℕ) (a : ℂ) : ℂ :=
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  (G⁻¹ (.inl 1) (.inr 0)*(-star a))*((1/3:ℂ)*(k:ℂ))+
    G⁻¹ (.inr 0) (.inr 0)*((2/9:ℂ)*(k:ℂ))+
    G⁻¹ (.inr 1) (.inr 0)*((1/9:ℂ)*(k:ℂ))

theorem ginibreFlatAngularTraceCoefficient_im_eq_zero (k : ℕ) (a : ℂ)
    (hG : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    (ginibreFlatAngularTraceCoefficient l k a).im=0 := by
  obtain ⟨hK,hΘ⟩ := star_ginibreFlatAugmentedInverse_angular_entries a hG
  have hMul {u v : ℂ} (hu : star u=u) (hv : star v=v) : star (u*v)=u*v := by
    rw [star_mul,hu,hv,mul_comm]
  have hReal (v : ℝ) : star (v:ℂ)=(v:ℂ) := Complex.conj_ofReal v
  have h₁ : star ((1/3:ℂ)*(k:ℂ))=(1/3:ℂ)*(k:ℂ) := by
    simpa using hReal ((1/3:ℝ)*(k:ℝ))
  have h₂ : star ((2/9:ℂ)*(k:ℂ))=(2/9:ℂ)*(k:ℂ) := by
    simpa using hReal ((2/9:ℝ)*(k:ℝ))
  have h₃ : star ((1/9:ℂ)*(k:ℂ))=(1/9:ℂ)*(k:ℂ) := by
    simpa using hReal ((1/9:ℝ)*(k:ℝ))
  have hStar : star (ginibreFlatAngularTraceCoefficient l k a)=ginibreFlatAngularTraceCoefficient l k a := by
    unfold ginibreFlatAngularTraceCoefficient
    dsimp only
    rw [star_add,star_add,hMul (hΘ 1 0) h₁,hMul (hK 0 0) h₂,hMul (hK 1 0) h₃]
  have h := congrArg Complex.im hStar
  rw [Complex.star_def,Complex.conj_im] at h
  linarith only [h]

end NHBandPoisson
