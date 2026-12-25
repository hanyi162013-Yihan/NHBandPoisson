module

public import NHBandPoisson.CrossoverSourcePositiveDefectTrace
public import NHBandPoisson.CrossoverSourcePositiveDefectJensen

/-! The translated positive action is coercive on defective sites and
has an exact scalar-plus-cross-term expansion on retained sites. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "G" => frameMassGram
local notation "S" => frameMassThreePointAverage
local notation "X" => crossoverSourcePositiveSiteCost
local notation "c" => schurScalarCoercivityConstant

def crossoverSourcePositiveLocalAction (e : Equiv.Perm J) (H : J → Mˣ) (A : M) (q : ℝ) (i : J) : ℝ :=
  Real.log (frameMassIncrementAverage e H i).det.re+X e H A i-(Fintype.card I:ℝ)*q-
    (1-q)*crossoverSourcePositiveLocalVolume e H i

def crossoverSourcePositiveScalarLocalAction (e : Equiv.Perm J) (H : J → Mˣ) (q : ℝ) (i : J) : ℝ :=
  Real.log (frameMassIncrementAverage e H i).det.re+q*(X e H 1 i-(Fintype.card I:ℝ))-
    (1-q)*crossoverSourcePositiveLocalVolume e H i

private theorem crossoverSourcePositive_log_det_ratio_eq (e : Equiv.Perm J) (H : J → Mˣ) (i : J) :
    let F := G ∘ H
    Real.log (S e F i).det.re-Real.log (F i).det.re = Real.log (frameMassIncrementAverage e H i).det.re := by
  intro F
  let B := frameMassIncrementAverage e H i
  have hDet : (S e F i).det = (F i).det * B.det := by
    rw [frameMassThreePointAverage_eq_increment_congruence]
    simp only [F,frameMassGram,B,Function.comp_apply,Matrix.det_mul]
    ring
  have hF : 0<(F i).det.re ∧ 0=(F i).det.im := Complex.pos_iff.mp (frameMassGram_posDef (H i)).det_pos
  have hB : 0<B.det.re := (Complex.pos_iff.mp (frameMassIncrementAverage_posDef e H i).det_pos).1
  rw [hDet,Complex.mul_re,← hF.2,zero_mul,sub_zero,Real.log_mul hF.1.ne' hB.ne']
  ring

theorem crossoverSourcePositiveScalarLocalAction_lower_gap (e : Equiv.Perm J) (H : J → Mˣ)
    {q : ℝ} (hq : 0≤q) (i : J) :
    (1-q)*crossoverSourcePositiveLocalGap e H i ≤ crossoverSourcePositiveScalarLocalAction e H q i := by
  let F := G ∘ H
  let T := S e F
  have h := log_det_re_sub_le_trace_mul_inv_sub_card (F i) (T i) (frameMassGram_posDef (H i))
    (frameMassThreePointAverage_posDef e F (fun j ↦ frameMassGram_posDef (H j)) i)
  have hRatio := crossoverSourcePositive_log_det_ratio_eq e H i
  have hCost : (F i*(T i)⁻¹).trace.re = X e H 1 i := by
    simp only [crossoverSourcePositiveSiteCost,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    rfl
  rw [hCost] at h
  have h₁ : -Real.log (frameMassIncrementAverage e H i).det.re ≤ X e H 1 i-(Fintype.card I:ℝ) :=
    by linarith only [h,hRatio]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hq
  unfold crossoverSourcePositiveLocalGap crossoverSourcePositiveScalarLocalAction
  linarith only [h₂]

theorem crossoverSourcePositiveLocalAction_lower_gap (e : Equiv.Perm J) (H : J → Mˣ) (A : M)
    {q : ℝ} (hq : 0≤q) (hDet : ‖A.det‖^2=q^Fintype.card I) (i : J) :
    (1-q)*crossoverSourcePositiveLocalGap e H i ≤ crossoverSourcePositiveLocalAction e H A q i := by
  let F := G ∘ H
  have h := crossoverSourcePositiveTrace_det_lower (F i) (S e F i) A (frameMassGram_posDef (H i))
    (frameMassThreePointAverage_posDef e F (fun j ↦ frameMassGram_posDef (H j)) i) hq hDet
  rw [crossoverSourcePositive_log_det_ratio_eq e H i] at h
  change q*(_-Real.log (frameMassIncrementAverage e H i).det.re) ≤ X e H A i at h
  unfold crossoverSourcePositiveLocalAction crossoverSourcePositiveLocalGap
  linarith only [h]

theorem crossoverSourcePositiveSiteCost_scalar_one (e : Equiv.Perm J) (H : J → Mˣ) (a : ℂ) (i : J) :
    X e H (a • (1:M)) i = ‖a‖^2*X e H 1 i := by
  have hNorm : star a*a = ((‖a‖^2:ℝ):ℂ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  unfold crossoverSourcePositiveSiteCost
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul]
  rw [smul_smul,mul_comm a,hNorm,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

set_option maxHeartbeats 4800000 in
theorem crossoverSourcePositiveLocalAction_lower_strict_energy
    (e : Equiv.Perm J) (H : J → Mˣ) (a : ℂ) (C : M) {q δ θ : ℝ}
    (ha : ‖a‖≤1) (hq : 0≤q) (hδ : 0≤δ) (hBulk : q≤1-δ)
    (hDet : ‖(a • (1:M)+C).det‖^2=q^Fintype.card I)
    (hθ : 0≤θ) (hθ' : θ≤1/2) (hθGap : 2*θ*(1+2/(3*c))≤δ/2) (i : J) :
    (δ/2)*crossoverSourcePositiveLocalGap e H i+θ*X e H C i-
      2*θ*((14/3:ℝ)*(Fintype.card I:ℝ)) ≤
      crossoverSourcePositiveLocalAction e H (a • (1:M)+C) q i := by
  let A : M := a • (1:M)+C
  let k := (Fintype.card I:ℝ)
  let Y := X e H C i
  let B := crossoverSourcePositiveLocalAction e H A q i
  let L := crossoverSourcePositiveLocalGap e H i
  let G' := Real.log (frameMassIncrementAverage e H i).det.re
  have hB : (1-q)*L ≤ B := crossoverSourcePositiveLocalAction_lower_gap e H A hq hDet i
  have hY : Y/2-3*k ≤ X e H A i := by
    have h := crossoverSourcePositiveSiteCost_sub_le e H A (a • (1:M)) i
    have hEq : A-a • (1:M)=C := by unfold A; abel
    rw [hEq,crossoverSourcePositiveSiteCost_scalar_one] at h
    have ha₂ : ‖a‖^2 ≤ 1 := by simpa only [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    have hScalar : ‖a‖^2*X e H 1 i ≤ X e H 1 i := mul_le_of_le_one_left
      (crossoverSourcePositiveSiteCost_nonneg e H 1 i) ha₂
    change Y ≤ 2*(X e H A i+‖a‖^2*X e H 1 i) at h
    exact (show Y/2-3*k ≤ Y/2-X e H 1 i by
      linarith only [show X e H 1 i≤3*k from crossoverSourcePositiveSiteCost_one_le e H i]).trans
      (by linarith only [h,hScalar])
  have hG : -|G'| ≤ q*G' := by
    have h := mul_le_mul_of_nonneg_left (neg_abs_le G') hq
    have hAbs := mul_le_of_le_one_left (abs_nonneg G') (hBulk.trans (sub_le_self _ hδ))
    linarith only [h,hAbs]
  have hRank : q*k ≤ k := mul_le_of_le_one_left (Nat.cast_nonneg _) (hBulk.trans (sub_le_self _ hδ))
  have hB' : (1-q)*L+Y/2-(4*k+|G'|) ≤ B := by
    change (1-q)*(G'-crossoverSourcePositiveLocalVolume e H i)+Y/2-(4*k+|G'|) ≤
      G'+X e H A i-k*q-(1-q)*crossoverSourcePositiveLocalVolume e H i
    linarith only [hY,hG,hRank]
  have hθ₀ : 0≤1-2*θ := by linarith only [hθ']
  have hMix := add_le_add (mul_le_mul_of_nonneg_left hB hθ₀)
    (mul_le_mul_of_nonneg_left hB' (by positivity : 0≤2*θ))
  have hMix' : (1-q)*L+θ*Y-2*θ*(4*k+|G'|) ≤ B := by linarith only [hMix]
  have hLog : |G'|≤2*k/3+(1+2/(3*c))*L := abs_log_det_re_frameMassIncrementAverage_le_localGap e H i
  have hLog' := mul_le_mul_of_nonneg_left hLog (by positivity : 0≤2*θ)
  have hL := crossoverSourcePositiveLocalGap_nonneg e H i
  have hRes := mul_le_mul_of_nonneg_right (show δ/2+2*θ*(1+2/(3*c))≤1-q by
    linarith only [hθGap,hBulk]) hL
  change (δ/2)*L+θ*Y-2*θ*((14/3:ℝ)*k) ≤ B
  linarith only [hMix',hLog',hRes]

theorem crossoverSourcePositiveLocalAction_add_scalar
    (e : Equiv.Perm J) (H : J → Mˣ) (a : ℂ) (C : M) (hC : C.trace=0) (q : ℝ) (i : J) :
    let F := G ∘ H
    let T := S e F
    crossoverSourcePositiveLocalAction e H (a • (1:M)+C) q i =
      crossoverSourcePositiveScalarLocalAction e H (‖a‖^2) i+X e H C i+
        2*(a*(Cᴴ*(F i*(T i)⁻¹-1)).trace).re+
        (‖a‖^2-q)*((Fintype.card I:ℝ)-crossoverSourcePositiveLocalVolume e H i) := by
  intro F T
  have hF : (F i).IsHermitian := (frameMassGram_posDef (H i)).isHermitian
  have hT : (T i).IsHermitian :=
    (frameMassThreePointAverage_posDef e F (fun j ↦ frameMassGram_posDef (H j)) i).isHermitian
  have h := ginibreSchurFrameCost_add_scalar (fun _ : Fin 1 ↦ F i) (fun _ : Fin 1 ↦ T i)
    C a (fun _ ↦ hF) (fun _ ↦ hT)
  simp only [ginibreSchurFrameCost,ginibreSchurFramePairing,Fin.sum_univ_one,Matrix.mul_one] at h
  have hTrace : (Cᴴ*(F i*(T i)⁻¹-1)).trace=(Cᴴ*F i*(T i)⁻¹).trace := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_conjTranspose,hC,star_zero,sub_zero,
      Matrix.mul_assoc]
  have hCost : X e H (a • (1:M)+C) i = ‖a‖^2*X e H 1 i+X e H C i+
      2*(a*(Cᴴ*F i*(T i)⁻¹).trace).re := by
    simpa only [crossoverSourcePositiveSiteCost,F,T,Function.comp_apply,Matrix.mul_one] using h
  unfold crossoverSourcePositiveLocalAction crossoverSourcePositiveScalarLocalAction
  rw [hTrace,hCost]
  ring

end NHBandPoisson
