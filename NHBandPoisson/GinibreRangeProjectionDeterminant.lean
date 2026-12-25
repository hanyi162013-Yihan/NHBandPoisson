module

public import NHBandPoisson.GinibreRankDeterminantBound

/-! The range projection of a perturbation has the rank and scaling used in Lemma 11.38. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

omit [Nonempty I] in
theorem exists_ginibreRangeProjection_scaling (B : M) :
    ∃ P : M, Pᴴ=P ∧ P*P=P ∧ P*B=B ∧
      ginibreComplexFrobeniusSq P=(B.rank:ℝ) ∧
      ∀ t : ℝ, ((1:M)-t • P).det=(((1-t):ℝ):ℂ)^B.rank := by
  let G := B*Bᴴ
  have hG : G.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  let U := hG.eigenvectorUnitary.val
  let e := hG.eigenvalues
  let s : Finset I := Finset.univ.filter (fun i ↦ e i≠0)
  let f (i : I) : ℂ := if i∈s then 1 else 0
  let F := Matrix.diagonal f
  let P := U*F*Uᴴ
  have hU : U*Uᴴ=1 := Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.property
  have hU' : Uᴴ*U=1 := Unitary.star_mul_self_of_mem hG.eigenvectorUnitary.property
  have hSp : G=U*Matrix.diagonal (fun i ↦ (e i:ℂ))*Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply,Function.comp_def,Unitary.coe_star,Matrix.star_eq_conjTranspose,RCLike.ofReal_eq_complex_ofReal,U,e] using hG.spectral_theorem
  have hF : Fᴴ=F := by
    rw [show Fᴴ=Matrix.diagonal (fun i ↦ star (f i)) from Matrix.diagonal_conjTranspose f]
    congr 1
    funext i
    simp [f,apply_ite]
  have hFF : F*F=F := by
    unfold F
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i∈s <;> simp [f,h]
  have hFG : F*Matrix.diagonal (fun i ↦ (e i:ℂ))=Matrix.diagonal (fun i ↦ (e i:ℂ)) := by
    unfold F
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : e i=0 <;> simp [f,s,h]
  have hP : Pᴴ=P := by
    simp only [P,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hF,Matrix.mul_assoc]
  have hPP : P*P=P := by
    calc
      _ = U*F*(Uᴴ*U)*F*Uᴴ := by simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [hU',Matrix.mul_one,Matrix.mul_assoc U F F,hFF]
  have hPG : P*G=G := by
    conv_lhs => rw [hSp]
    calc
      _ = U*F*(Uᴴ*U)*Matrix.diagonal (fun i ↦ (e i:ℂ))*Uᴴ := by
        simp only [P,Matrix.mul_assoc]
      _ = _ := by rw [hU',Matrix.mul_one,Matrix.mul_assoc U F,hFG,← hSp]
  have hPB : P*B=B := by
    let C : M := (1-P)*B
    have hC : C*Cᴴ=0 := by
      calc
        _ = ((1-P)*G)*(1-P)ᴴ := by
          simp only [C,G,Matrix.conjTranspose_mul,Matrix.mul_assoc]
        _ = _ := by rw [Matrix.sub_mul,Matrix.one_mul,hPG,sub_self,Matrix.zero_mul]
    have hc := Matrix.l2_opNorm_conjTranspose_mul_self Cᴴ
    rw [Matrix.conjTranspose_conjTranspose,hC,norm_zero,Matrix.l2_opNorm_conjTranspose,← pow_two] at hc
    have hz : C=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg C])
    change (1-P)*B=0 at hz
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz
    exact hz.symm
  have hRank : s.card=B.rank := by
    rw [← Matrix.rank_self_mul_conjTranspose B]
    change s.card=G.rank
    rw [hG.rank_eq_card_non_zero_eigs]
    simp [s,e,Fintype.card_subtype]
  have hPF : ginibreComplexFrobeniusSq P=(B.rank:ℝ) := by
    rw [ginibreComplexFrobeniusSq_eq_trace_re,hP,hPP]
    have hTr : P.trace=F.trace := by
      unfold P
      rw [Matrix.trace_mul_comm (U*F) Uᴴ,← Matrix.mul_assoc,hU',Matrix.one_mul]
    rw [hTr]
    unfold F
    rw [Matrix.trace_diagonal,Complex.re_sum]
    have hr (i : I) : (f i).re=if i∈s then (1:ℝ) else 0 := by
      by_cases h : i∈s <;> simp [f,h]
    simp_rw [hr]
    rw [← Finset.sum_filter]
    simp [hRank]
  refine ⟨P,hP,hPP,hPB,hPF,fun t ↦ ?_⟩
  have hFac : (1:M)-t • P=U*((1:M)-t • F)*Uᴴ := by
    unfold P
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,hU]
  rw [hFac,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hU,Matrix.det_one,one_mul]
  have hD : (1:M)-t • F=Matrix.diagonal (fun i ↦ if i∈s then (((1-t):ℝ):ℂ) else 1) := by
    unfold F
    ext i j
    by_cases hi : i=j
    · subst j
      by_cases h : i∈s <;>
        simp [Matrix.sub_apply,Matrix.smul_apply,
          Complex.real_smul,f,h,Complex.ofReal_sub]
    · simp [Matrix.sub_apply,Matrix.smul_apply,hi]
  rw [hD,Matrix.det_diagonal,← Finset.prod_filter]
  simp [hRank]

theorem norm_det_ginibreLowRank (T B : M) :
    ‖((1:M)+T+B).det‖≤(1+‖B‖)^B.rank *
      Real.exp (T.trace.re+2*ginibreComplexFrobeniusSq T+7*(B.rank:ℝ)) := by
  obtain ⟨P,hP,hPP,hPB,hR,hD⟩ := exists_ginibreRangeProjection_scaling B
  refine norm_det_ginibreLowRank_of_projection T B P B.rank hP hPP hPB hR ?_
  simpa only [sub_sub_cancel] using hD (1-(1+‖B‖)⁻¹)

end NHBandPoisson
