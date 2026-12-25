module

public import NHBandPoisson.CrossoverRankOneRegularDeterminant

/-! The scalar trace-log bound for the operator with independent
edge phases, after the defective increments have been zeroed. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneScalarMatrix (z : ℂ) : M := z • (1:M)

@[simp]
theorem norm_crossoverRankOneScalarMatrix (z : ℂ) :
    ‖crossoverRankOneScalarMatrix z‖ = ‖z‖ := by
  simp [crossoverRankOneScalarMatrix]

@[simp]
theorem trace_crossoverRankOneScalarMatrix (z : ℂ) :
    (crossoverRankOneScalarMatrix z).trace = z := by
  simp [crossoverRankOneScalarMatrix,smul_eq_mul]

theorem crossoverRankOneScalarMatrix_sub (x y : ℂ) :
    crossoverRankOneScalarMatrix x-crossoverRankOneScalarMatrix y =
      crossoverRankOneScalarMatrix (x-y) := by
  simp only [crossoverRankOneScalarMatrix,sub_smul]

def crossoverRankOneLocalGauged (b y : J → ℝ) (R : J → ℂ) (a : ℂ) :=
  crossoverLocalGaugedAugmented
    (fun i ↦ crossoverRankOneScalarMatrix (Real.exp (-b (prev i)/2):ℂ))
    (fun i ↦ crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ))
    (fun i ↦ crossoverRankOneScalarMatrix (R i))
    (fun i ↦ crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y i:ℂ)))) a

private theorem crossoverRankOneScalarMatrix_phase_affine {y r : ℝ}
    (hy : |y| ≤ r) (hr : r ≤ 1) :
    GinibreAffineMatrixControl r ((1:ℝ)*(Real.exp 1+1))
      (crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y:ℂ)))) 1
      (crossoverRankOneScalarMatrix (-Complex.I*(y:ℂ))) := by
  let z := -Complex.I*(y:ℂ)
  have hz : ‖z‖=|y| := by simp [z,Complex.norm_real,Real.norm_eq_abs]
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans hy
  have hz₁ : ‖z‖≤1 := (hz.trans_le hy).trans hr
  have hC : 1 ≤ (1:ℝ)*(Real.exp 1+1) := by
    rw [one_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hOne : crossoverRankOneScalarMatrix 1 = 1 := one_smul _ _
  refine ⟨by positivity,(norm_crossoverRankOneScalarMatrix z).trans_le ?_,?_⟩
  · rw [hz]
    exact hy.trans (le_mul_of_one_le_left hr₀ hC)
  · rw [← hOne,crossoverRankOneScalarMatrix_sub,crossoverRankOneScalarMatrix_sub,
      norm_crossoverRankOneScalarMatrix]
    exact (Complex.norm_exp_sub_one_sub_id_le hz₁).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (hz.trans_le hy) 2).trans
        (le_mul_of_one_le_left (sq_nonneg _) hC))

private theorem abs_sum_exp_sub_one_le {X : Type*} [Fintype X] (x : X → ℝ)
    (hx : ∀ i, |x i|≤1) :
    |∑ i, (Real.exp (x i)-1)| ≤ |∑ i, x i|+∑ i, (x i)^2 := by
  have he (i : X) : Real.exp (x i)-1=x i+(Real.exp (x i)-1-x i) := by ring
  rw [show (∑ i, (Real.exp (x i)-1)) = ∑ i, (x i+(Real.exp (x i)-1-x i)) from
    Finset.sum_congr rfl (fun i _ ↦ he i),Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    Real.abs_exp_sub_one_sub_id_le (hx i))

theorem crossoverRankOneLocalFrame_trace_bounds (b : J → ℝ) (hb : ∀ i, |b i|≤2) :
    let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b (prev i)/2):ℂ)
    let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let E := 4*(|∑ i, b i|/2+(∑ i, (b i)^2)/4)
    let B (i : J) := ginibreSpecialLinearFrameBlocks (g i-1) (h i-1)
    ‖∑ i, (B i).leftMean.trace‖≤E ∧ ‖∑ i, (B i).rightMean.trace‖≤E ∧
      ‖∑ i, (B i).topLeft.trace‖≤E ∧ ‖∑ i, (B i).topRight.trace‖≤E ∧
      ‖∑ i, (B i).bottomLeft.trace‖≤E ∧ ‖∑ i, (B i).bottomRight.trace‖≤E := by
  intro g h E B
  let D := |∑ i, b i|/2+(∑ i, (b i)^2)/4
  have hD : 0 ≤ D := by unfold D; positivity
  have hp (t : ℝ) (ht : |t|=1) :
      |∑ i, (Real.exp (t*b i/2)-1)| ≤ D := by
    have hAbs (i : J) : |t*b i/2|=|b i|/2 := by
      rw [abs_div,abs_mul,ht,one_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := abs_sum_exp_sub_one_le (fun i ↦ t*b i/2) (fun i ↦ by rw [hAbs]; linarith only [hb i])
    refine h.trans_eq ?_
    have ht₂ : t^2=1 := by rw [← sq_abs,ht]; norm_num
    unfold D
    simp only [← Finset.sum_div,← Finset.mul_sum,abs_div,abs_mul,ht,one_mul,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),div_pow,mul_pow,ht₂,show (2:ℝ)^2=4 by norm_num]
  have hg : ‖∑ i, (g i-1).trace‖≤D := by
    simp only [g,Matrix.trace_sub,trace_crossoverRankOneScalarMatrix,Matrix.trace_one,
      Fintype.card_fin,Nat.cast_one,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs]
    rw [Equiv.sum_comp prev (fun i ↦ Real.exp (-b i/2)-1)]
    simpa only [neg_one_mul] using hp (-1) (by norm_num)
  have hh : ‖∑ i, (h i-1).trace‖≤D := by
    simp only [h,Matrix.trace_sub,trace_crossoverRankOneScalarMatrix,Matrix.trace_one,
      Fintype.card_fin,Nat.cast_one,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs]
    simpa only [one_mul] using hp 1 (by norm_num)
  let C := GinibreSpecialLinearBlocks.sum (fun i ↦ (B i).map Matrix.trace)
  change ‖C.leftMean‖≤4*D ∧ ‖C.rightMean‖≤4*D ∧ ‖C.topLeft‖≤4*D ∧
    ‖C.topRight‖≤4*D ∧ ‖C.bottomLeft‖≤4*D ∧ ‖C.bottomRight‖≤4*D
  unfold C B
  rw [sum_trace_ginibreSpecialLinearFrameBlocks]
  exact ginibreSpecialLinearFormula_trace_bounds _ _ hD hg hh

set_option maxHeartbeats 2400000 in
/-- The bound keeps the real linear sum of the positive increments.
The angular linear term contributes no absolute weight, even with
arbitrary total angle after a defect cut. -/
theorem exists_crossoverRankOneLocalDeterminant_abs_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 < K ∧ ∀ (l : ℕ), 3 ≤ l+1 → ∀ a : ℂ, δ ≤ 1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (R : Fin (l+1) → ℂ) (r : Fin (l+1) → ℝ),
      (∀ i, 0 ≤ r i ∧ r i ≤ ε) →
      (∀ i, |b ((finRotate (l+1)).symm i)| ≤ r i ∧ |b i| ≤ r i ∧
        |b (finRotate (l+1) i)| ≤ r i ∧ |y i| ≤ r i ∧ ‖R i-((1-‖a‖^2:ℝ):ℂ)‖ ≤ r i) →
      ∀ H : ℝ, 0 ≤ H → ‖∑ i, (R i-((1-‖a‖^2:ℝ):ℂ))‖ ≤ H →
      (IsUnit (crossoverRankOneLocalGauged b y R a).det ∧
        ‖(crossoverRankOneLocalGauged b y R a)⁻¹‖ ≤ K) ∧
      ‖(crossoverRankOneLocalGauged b y R a).det‖ ≤
        ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖ *
          Real.exp (C*((∑ i, (r i)^2)+|∑ i, b i|+(∑ i, (b i)^2)+H)) := by
  obtain ⟨ε,C,T,hε,hC,hT,hLog⟩ := exists_crossoverLocalScalarDeterminant_log_error_and_norm
    (k := 1) (by decide) hδ
  let K := (2+(2/3)*δ⁻¹)^2*(δ⁻¹+9/2)
  have hK : 0 < K := by unfold K; positivity
  let η := min ε 1
  refine ⟨η,2*C+K,T,lt_min hε zero_lt_one,by positivity,hT,?_⟩
  intro l hl a ha b y R r hr hSize H hH hRad
  let g (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
  let h (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
  let V (i : Fin (l+1)) := crossoverRankOneScalarMatrix (Complex.exp (-Complex.I*(y i:ℂ)))
  let V₁ (i : Fin (l+1)) := crossoverRankOneScalarMatrix (-Complex.I*(y i:ℂ))
  let R' (i : Fin (l+1)) := crossoverRankOneScalarMatrix (R i)
  let E := 4*(|∑ i, b i|/2+(∑ i, (b i)^2)/4)
  have hb (i : Fin (l+1)) : |b i| ≤ 2 :=
    (hSize i).2.1.trans ((hr i).2.trans ((min_le_right _ _).trans (by norm_num)))
  have hExp {x : ℝ} (hx : |x| ≤ 2) :
      ‖crossoverRankOneScalarMatrix (Real.exp (x/2):ℂ) - 1‖ ≤ |x| := by
    rw [← show crossoverRankOneScalarMatrix 1=1 from one_smul _ _,
      crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have h := Real.abs_exp_sub_one_le (x := x/2) (by rw [abs_div]; norm_num; linarith)
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    exact h.trans_eq (by ring)
  have hFields (i : Fin (l+1)) :
      ‖g i-1‖≤r i ∧ ‖h i-1‖≤r i ∧ ‖g (finRotate (l+1) i)-1‖≤r i ∧
        ‖h (finRotate (l+1) i)-1‖≤r i ∧ ‖R' i-((1-‖a‖^2:ℝ):ℂ) • (1:M)‖≤r i ∧
        GinibreAffineMatrixControl (r i) (((1:ℕ):ℝ)*(Real.exp 1+1)) (V i) 1 (V₁ i) := by
    obtain ⟨hPrev,hB,hNext,hY,hR⟩ := hSize i
    refine ⟨?_,(hExp (hb i)).trans hB,?_,(hExp (hb (finRotate (l+1) i))).trans hNext,?_,
      by simpa only [Nat.cast_one] using
        crossoverRankOneScalarMatrix_phase_affine hY ((hr i).2.trans (min_le_right _ _))⟩
    · unfold g
      exact (hExp (by rw [abs_neg]; exact hb _)).trans (by rwa [abs_neg])
    · unfold g
      rw [Equiv.symm_apply_apply]
      exact (hExp (by rw [abs_neg]; exact hb _)).trans (by rwa [abs_neg])
    · change ‖crossoverRankOneScalarMatrix (R i) -
        crossoverRankOneScalarMatrix ((1-‖a‖^2:ℝ):ℂ)‖ ≤ r i
      simpa only [crossoverRankOneScalarMatrix_sub,norm_crossoverRankOneScalarMatrix] using hR
  obtain ⟨_,hInverse,z,hDet,hErr⟩ := hLog l hl a ha g h R' V V₁ r
    (fun i ↦ ⟨(hr i).1,(hr i).2.trans (min_le_left _ _)⟩) hFields E
    (by unfold E; positivity) (crossoverRankOneLocalFrame_trace_bounds b hb)
  let G := ginibreFlatAugmentedSiteEdge (l+1) a
  let q := (1:ℂ)*G⁻¹ (.inl 0) (.inl 0)
  let ω := ginibreFlatAngularTraceCoefficient l 1 a*(∑ i, (V₁ i).trace)
  let v := ∑ i, (R i-((1-‖a‖^2:ℝ):ℂ))
  have hq : ‖q‖≤K := by
    simpa only [q,K,G,Nat.cast_one,one_mul] using
      norm_ginibreFlatRadialTraceCoefficient_le (k:=1) (l:=l) a hδ ha
  have hω : ω.re=0 := by
    have hG := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le l a hδ ha).1
    unfold ω V₁
    rw [ginibreFlatAngularTraceCoefficient_eq_half 1 a hG,
      show ((1:ℕ):ℂ)/2 = ((1/2:ℝ):ℂ) by simp]
    simp [trace_crossoverRankOneScalarMatrix,← Finset.mul_sum,← Complex.ofReal_sum,
      Complex.mul_re,Complex.mul_im]
  have hErr' : ‖z-q*v-ω‖≤C*((∑ i, (r i)^2)+E) := by
    simpa only [q,G,ω,v,R',Nat.cast_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
      Fintype.card_fin,smul_eq_mul,mul_one,trace_crossoverRankOneScalarMatrix] using hErr
  have hReal := (Complex.re_le_norm (z-q*v-ω)).trans hErr'
  rw [Complex.sub_re,Complex.sub_re,hω,sub_zero] at hReal
  have hV := (Complex.re_le_norm (q*v)).trans
    ((norm_mul q v).le.trans (mul_le_mul hq hRad (norm_nonneg _) hK.le))
  refine ⟨hInverse,?_⟩
  change ‖(crossoverLocalGaugedAugmented g h R' V a).det‖ ≤ _
  rw [hDet,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold E at hReal
  have hR₂ : 0 ≤ ∑ i, (r i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB₂ : 0 ≤ ∑ i, (b i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith only [hReal,hV,hH,abs_nonneg (∑ i, b i),mul_nonneg hC.le hR₂,
    mul_nonneg hC.le hB₂,mul_nonneg hC.le hH,
    mul_nonneg hK.le hR₂,mul_nonneg hK.le hB₂,mul_nonneg hK.le (abs_nonneg (∑ i, b i))]

end NHBandPoisson
