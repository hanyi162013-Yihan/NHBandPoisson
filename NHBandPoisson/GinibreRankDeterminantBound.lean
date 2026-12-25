module

public import NHBandPoisson.GinibreDeterminantTraceBound

/-! A low-rank perturbation costs a power of its norm in the determinant bound. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ
local notation "HS" => ginibreComplexFrobeniusSq

private theorem ginibreProjectionContractions (P : M) (hP : Pᴴ=P) (hPP : P*P=P)
    {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) :
    ‖P‖≤1 ∧ ‖(1:M)-t • P‖≤1 := by
  let U := (1:M)-(2:ℝ) • P
  have hU : Uᴴ*U=1 := by
    simp only [U,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
      star_trivial,hP,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,
      Matrix.smul_mul,Matrix.mul_smul,hPP]
    module
  have hu : U∈Matrix.unitaryGroup I ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hu₁ : ‖U‖≤1 :=
    (CStarRing.norm_coe_unitary (⟨U,hu⟩ : unitary M)).le
  have hP' : P=(1/2:ℝ) • ((1:M)-U) := by unfold U; module
  have hS : (1:M)-t • P = (1-t/2) • (1:M)+(t/2) • U := by unfold U; module
  constructor
  · rw [hP',norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    calc
      _ ≤ (1/2:ℝ)*(‖(1:M)‖+‖U‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ _ := by linarith [show ‖(1:M)‖≤1 from norm_one.le]
  · have h0 : 0≤1-t/2 := by linarith
    have h1 : 0≤t/2 := by positivity
    rw [hS]
    calc
      _ ≤ ‖(1-t/2) • (1:M)‖+‖(t/2) • U‖ := norm_add_le _ _
      _ = (1-t/2)*‖(1:M)‖+(t/2)*‖U‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg h0,Real.norm_of_nonneg h1]
      _ ≤ (1-t/2)*1+(t/2)*1 := add_le_add
        (mul_le_mul_of_nonneg_left norm_one.le h0) (mul_le_mul_of_nonneg_left hu₁ h1)
      _ = _ := by ring

theorem norm_det_ginibreLowRank_of_projection
    (T B P : M) (r : ℕ) (hP : Pᴴ=P) (hPP : P*P=P) (hPB : P*B=B)
    (hRank : HS P=(r:ℝ))
    (hDet : (((1:M)-(1-(1+‖B‖)⁻¹) • P).det) = (((1+‖B‖)⁻¹:ℝ):ℂ)^r) :
    ‖((1:M)+T+B).det‖≤(1+‖B‖)^r *
      Real.exp (T.trace.re+2*HS T+7*(r:ℝ)) := by
  let c := (1+‖B‖)⁻¹
  let t := 1-c
  let S := (1:M)-t • P
  let D := c • B-t • P
  let K := S*T+D
  have h₀ : 0<1+‖B‖ := by positivity
  have hc : 0<c := inv_pos.mpr h₀
  have hc₁ : c≤1 := (inv_le_one₀ h₀).mpr (by linarith [norm_nonneg B])
  have ht : 0≤t := sub_nonneg.mpr hc₁
  have ht₁ : t≤1 := by unfold t; linarith
  obtain ⟨hPn,hSn⟩ := ginibreProjectionContractions P hP hPP ht ht₁
  have hSB : S*B=c • B := by
    unfold S
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,hPB]
    calc
      _ = (1:ℝ) • B-t • B := by rw [one_smul]
      _ = c • B := by rw [← sub_smul,show 1-t=c by unfold t; ring]
  have hFactor : S*((1:M)+T+B)=1+K := by
    change S*((1:M)+T+B)=1+(S*T+D)
    rw [Matrix.mul_add,Matrix.mul_add,Matrix.mul_one,hSB]
    unfold S D
    abel
  have hD : ‖D‖≤2 := by
    have hb : c*‖B‖≤1 := by
      change (1+‖B‖)⁻¹*‖B‖≤1
      rw [mul_comm,← div_eq_mul_inv]
      exact (div_le_iff₀ h₀).mpr (by linarith)
    unfold D
    calc
      _ ≤ ‖c • B‖+‖t • P‖ := norm_sub_le _ _
      _ = c*‖B‖+t*‖P‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hc.le,Real.norm_of_nonneg ht]
      _ ≤ 1+1 := add_le_add hb ((mul_le_mul_of_nonneg_left hPn ht).trans (by simpa using ht₁))
      _ = _ := by norm_num
  have hPD : P*D=D := by
    simp only [D,Matrix.mul_sub,Matrix.mul_smul,hPB,hPP]
  have hDD : Dᴴ=Dᴴ*P := by
    rw [← hP,← Matrix.conjTranspose_mul,hPD]
  have hDF : HS D≤4*(r:ℝ) := by
    calc
      _ = HS Dᴴ := (ginibreComplexFrobeniusSq_adj _).symm
      _ = HS (Dᴴ*P) := congrArg HS hDD
      _ ≤ ‖Dᴴ‖^2*HS P := ginibreComplexFrobeniusSq_mul_le _ _
      _ ≤ _ := by
        rw [Matrix.l2_opNorm_conjTranspose,hRank]
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg D]) (by positivity)
  have hTF : HS (S*T)≤HS T := by
    refine (ginibreComplexFrobeniusSq_mul_le S T).trans ?_
    exact mul_le_of_le_one_left (ginibreComplexFrobeniusSq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hSn)
  have hKF : HS K≤2*(HS T+4*(r:ℝ)) :=
    (ginibreComplexFrobeniusSq_add_le _ _).trans (by gcongr)
  have hDTr : D.trace.re≤2*(r:ℝ) := by
    apply (Complex.re_le_norm _).trans
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← hPD]
    exact (sq_norm_trace_mul_le_ginibreComplexFrobeniusSq P D).trans (by
      rw [hRank]
      nlinarith [mul_le_mul_of_nonneg_left hDF (show (0:ℝ)≤r by positivity)])
  have hTr : K.trace.re≤T.trace.re+2*(r:ℝ)+((r:ℝ)+HS T)/2 := by
    have h := norm_trace_mul_le_ginibreFrobenius_mean P T
    rw [hRank] at h
    have hRe : -((P*T).trace).re≤((r:ℝ)+HS T)/2 :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h)
    have hMean : 0≤((r:ℝ)+HS T)/2 :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _) (ginibreComplexFrobeniusSq_nonneg T)) (by norm_num)
    have hTt : t*(-((P*T).trace).re)≤((r:ℝ)+HS T)/2 :=
      (mul_le_mul_of_nonneg_left hRe ht).trans (mul_le_of_le_one_left hMean ht₁)
    unfold K S
    simp only [Matrix.trace_add,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.trace_sub,
      Matrix.trace_smul,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith
  have hE : Real.exp (K.trace.re+HS K/2) ≤ Real.exp (T.trace.re+2*HS T+7*(r:ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith [ginibreComplexFrobeniusSq_nonneg T,show (0:ℝ)≤r by positivity]
  have hn := (norm_det_one_add_le_exp_ginibreTraceFrobenius K).trans hE
  rw [← hFactor,Matrix.det_mul,norm_mul,show S.det=(c:ℂ)^r from hDet,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg hc.le] at hn
  apply le_of_mul_le_mul_left _ (pow_pos hc r)
  have hCanc : c^r*(1+‖B‖)^r=1 := by
    rw [← mul_pow]
    unfold c
    rw [inv_mul_cancel₀ h₀.ne',one_pow]
  rwa [← mul_assoc,hCanc,one_mul]

end NHBandPoisson
