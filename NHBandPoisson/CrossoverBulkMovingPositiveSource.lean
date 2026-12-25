module

public import NHBandPoisson.CrossoverSourcePositiveShiftedEnvelope
public import Mathlib.Analysis.Complex.Exponential

/-! Source perturbations in the positive frame can be compared on the
same frame by bounding the quadratic cost on a bounded source set. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 2800000 in
theorem exists_crossoverSourcePositiveShiftedExponent_affine (W : ℝ) (a : ℂ) (T Z : M) (u : X) :
    ∃ b c : ℝ, ∀ t : ℝ,
      crossoverSourcePositiveShiftedExponent W a (T+t • Z) u =
        crossoverSourcePositiveShiftedExponent W a T u+t*b+t^2*c := by
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let P := a • (1:M)+(e:ℂ) • T
  let Q := (e:ℂ) • Z
  let H := ginibreFramePhysicalPrefix u
  let F₀ := ginibreFrameSiteMass H
  let S₀ := ginibreFrameSmoothedMass (finRotate (l+1)) H
  let b := (ginibreSchurFramePairing F₀ S₀ P Q+ginibreSchurFramePairing F₀ S₀ Q P).re
  let c := ginibreSchurFrameCost F₀ S₀ Q
  refine ⟨-W*b,-W*c,?_⟩
  intro t
  have hPQ : a • (1:M)+(e:ℂ) • (T+t • Z)=P+t • Q := by
    unfold P Q
    rw [smul_add,add_assoc,smul_comm]
  have hCost : ginibreRingPhysicalSchurCost u (P+t • Q)=
      ginibreRingPhysicalSchurCost u P+t*b+t^2*c := by
    have hAdj : (P+t • Q)ᴴ=Pᴴ+t • Qᴴ := by simp only [conjTranspose_add,conjTranspose_smul,star_trivial]
    unfold b c
    simp only [ginibreRingPhysicalSchurCost,ginibreSchurFrameCost,ginibreSchurFramePairing]
    change (∑ i, ((P+t • Q)ᴴ*F₀ i*(P+t • Q)*(S₀ i)⁻¹).trace).re=
      (∑ i,(Pᴴ*F₀ i*P*(S₀ i)⁻¹).trace).re+t*((∑ i,(Pᴴ*F₀ i*Q*(S₀ i)⁻¹).trace)+
        (∑ i,(Qᴴ*F₀ i*P*(S₀ i)⁻¹).trace)).re+t^2*(∑ i,(Qᴴ*F₀ i*Q*(S₀ i)⁻¹).trace).re
    rw [hAdj]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul]
    simp only [Finset.sum_add_distrib,Complex.real_smul,← Finset.mul_sum,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  unfold crossoverSourcePositiveShiftedExponent
  change -W*(ginibreRingPhysicalSchurCost u (a • (1:M)+(e:ℂ) • (T+t • Z))-
      ‖a‖^2*ginibreRingPhysicalSchurCost u 1) =
    -W*(ginibreRingPhysicalSchurCost u P-‖a‖^2*ginibreRingPhysicalSchurCost u 1)+t*(-W*b)+t^2*(-W*c)
  rw [hPQ,hCost]
  ring

set_option maxHeartbeats 3700000 in
theorem exists_abs_crossoverSourcePositiveShiftedExponent_sub_le
    (rank : ℕ) : ∃ C>0,∀ {l : ℕ} {W : ℝ},0<W → ∀ (a : ℂ),‖a‖≤1 → ∀ (u : GinibreHermitianComponent (rank+1)→RingIncrements (l+1)),
      (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField u i)≤1/160) →
      ∀ {V P : ℝ},0≤P →
      (∀ T : Matrix (Fin (rank+1)) (Fin (rank+1)) ℂ,‖T‖≤V+1 → T.trace=0 → crossoverSourcePositiveFiniteCost W T u≤P) →
      ∀ (T₀ T₁ : Matrix (Fin (rank+1)) (Fin (rank+1)) ℂ),‖T₀‖≤V → ‖T₁-T₀‖≤1 → T₀.trace=0 → T₁.trace=0 →
      let Q := W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
      |crossoverSourcePositiveShiftedExponent W a T₁ u-crossoverSourcePositiveShiftedExponent W a T₀ u| ≤
        3*‖T₁-T₀‖*(P+C*Real.sqrt P*Real.sqrt Q) := by
  obtain ⟨C,hC,H⟩ := exists_abs_ginibreRingPhysicalSchurMixedError_le rank
  refine ⟨C,hC,?_⟩
  intro l W hW a ha u hSize V P hP hBound T₀ T₁ hT₀ hT₁ hTrace₀ hTrace₁ Q
  let e := (Real.sqrt (W*(l+1:ℝ)))⁻¹
  let f (T : Matrix (Fin (rank+1)) (Fin (rank+1)) ℂ) := crossoverSourcePositiveShiftedExponent W a T u
  let K := P+C*Real.sqrt P*Real.sqrt Q
  have hK : 0≤K := by unfold K; positivity
  have hAbs (T : Matrix (Fin (rank+1)) (Fin (rank+1)) ℂ) (hT : ‖T‖≤V+1) (hTr : T.trace=0) : |f T|≤K := by
    unfold f
    rw [crossoverSourcePositiveShiftedExponent_eq W a T hTr]
    let B := crossoverSourcePositiveFiniteCost W T u
    have hB : 0≤B := crossoverSourcePositiveFiniteCost_nonneg hW.le T u
    have hBP : B≤P := hBound T hT hTr
    have hMixed := mul_le_mul_of_nonneg_left (H u a ((e:ℂ) • T) ha hSize) hW.le
    have hEq : W*(C*Real.sqrt (ginibreRingPhysicalSchurCost u ((e:ℂ) • T))*
        Real.sqrt (ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u))) =
        C*Real.sqrt B*Real.sqrt Q := by
      let U := ginibreRingPhysicalSchurCost u ((e:ℂ) • T)
      let R := ginibreFrameFieldQuartic (ginibreFrameClosedTangentField u)
      change W*(C*Real.sqrt U*Real.sqrt R)=C*Real.sqrt (W*U)*Real.sqrt (W*R)
      rw [Real.sqrt_mul hW.le U,Real.sqrt_mul hW.le R]
      calc
        _ = (Real.sqrt W)^2*(C*Real.sqrt U*Real.sqrt R) := by rw [Real.sq_sqrt hW.le]
        _ = _ := by ring
    rw [hEq] at hMixed
    change |-B-W*ginibreRingPhysicalSchurMixedError a u ((e:ℂ) • T)|≤K
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_of_nonneg hB,abs_mul,abs_of_nonneg hW.le]
    exact add_le_add hBP (hMixed.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBP) hC.le) (Real.sqrt_nonneg _)))
  let t := ‖T₁-T₀‖
  by_cases ht : t=0
  · have h : T₁=T₀ := sub_eq_zero.mp (norm_eq_zero.mp ht)
    simp [h]
  have ht₀ : 0<t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
  let Z := t⁻¹ • (T₁-T₀)
  have hZ : ‖Z‖=1 := by
    unfold Z
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le)]
    exact inv_mul_cancel₀ ht
  have hZTr : Z.trace=0 := by simp only [Z,trace_smul,trace_sub,hTrace₀,hTrace₁,sub_self,smul_zero]
  have hT : T₀+t • Z=T₁ := by unfold Z; rw [smul_smul,mul_inv_cancel₀ ht,one_smul,add_sub_cancel]
  obtain ⟨b,c,hPoly⟩ := exists_crossoverSourcePositiveShiftedExponent_affine W a T₀ Z u
  have hP₁ : f (T₀+Z)=f T₀+b+c := by simpa only [one_smul,one_mul,one_pow] using hPoly 1
  have hP₂ : f (T₀-Z)=f T₀-b+c := by simpa [sub_eq_add_neg] using hPoly (-1)
  have hA₀ : |f T₀|≤K := hAbs _ (hT₀.trans (le_add_of_nonneg_right zero_le_one)) hTrace₀
  have hA₁ : |f (T₀+Z)|≤K := hAbs _ ((norm_add_le _ _).trans (by rw [hZ]; gcongr)) (by simp [trace_add,hTrace₀,hZTr])
  have hA₂ : |f (T₀-Z)|≤K := hAbs _ ((norm_sub_le _ _).trans (by rw [hZ]; gcongr)) (by simp [trace_sub,hTrace₀,hZTr])
  have hb : |b|≤K := by
    have h := (abs_sub (f (T₀+Z)) (f (T₀-Z))).trans (add_le_add hA₁ hA₂)
    rw [show f (T₀+Z)-f (T₀-Z)=2*b by rw [hP₁,hP₂]; ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith only [h]
  have hc : |c|≤2*K := by
    have h := abs_sub (f (T₀+Z)+f (T₀-Z)) (2*f T₀)
    rw [show f (T₀+Z)+f (T₀-Z)-2*f T₀=2*c by rw [hP₁,hP₂]; ring,
      abs_mul,abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    have hSum := (abs_add_le (f (T₀+Z)) (f (T₀-Z))).trans (add_le_add hA₁ hA₂)
    linarith only [h,hSum,hA₀]
  change |f T₁-f T₀|≤3*t*K
  have hEq : f T₁-f T₀=t*b+t^2*c := by
    have h : f (T₀+t • Z)=f T₀+t*b+t^2*c := hPoly t
    rw [hT] at h
    linarith only [h]
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht₀.le,abs_of_nonneg (sq_nonneg t)]
  have ht₂ : t^2≤t := by rw [pow_two]; exact mul_le_of_le_one_right ht₀.le hT₁
  have h1 := mul_le_mul_of_nonneg_left hb ht₀.le
  have h2 := mul_le_mul hc ht₂ (sq_nonneg t) (by positivity : 0≤2*K)
  linarith only [h1,h2]

end NHBandPoisson
