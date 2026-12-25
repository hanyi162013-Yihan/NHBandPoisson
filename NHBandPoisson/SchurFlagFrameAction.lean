module

public import NHBandPoisson.SchurFlagTraceLogBound

/-! The Jensen gap and the marked action for positive frame masses. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace NHBandPoisson

theorem sum_mul_log_det_re_le_log_det_re_weighted_sum {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    (B : I → Matrix J J ℂ) (hB : ∀ i, (B i).PosDef)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (C : Matrix J J ℂ) (hC : C.PosDef) (hSum : ∑ i, (p i : ℂ) • B i = C) :
    ∑ i, p i * Real.log (B i).det.re ≤ Real.log C.det.re := by
  let d := (Fintype.card J : ℝ)
  have hTrace (i : I) : p i * (B i * C⁻¹).trace.re =
      (((p i : ℂ) • B i)*C⁻¹).trace.re := by
    rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hTraceSum : (∑ i, p i * (B i * C⁻¹).trace.re) = d := by
    simp_rw [hTrace]
    change (∑ i, Complex.reCLM ((((p i : ℂ) • B i)*C⁻¹).trace)) = _
    rw [← map_sum,← Matrix.trace_sum,← Matrix.sum_mul,hSum,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit),Matrix.trace_one]
    simp [d]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (log_det_re_sub_le_trace_mul_inv_sub_card (B i) C (hB i) hC) (hp i)
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hpSum,one_mul,hTraceSum] at h
  change ∑ i, p i * Real.log (B i).det.re - Real.log C.det.re ≤ d-d at h
  linarith only [h]

def frameMassThreePointAverage {I J : Type*} [Fintype J] [DecidableEq J]
    (e : Equiv.Perm I) (B : I → Matrix J J ℂ) (i : I) : Matrix J J ℂ :=
  (1/3 : ℂ) • (B (e.symm i) + B i + B (e i))

theorem frameMassThreePointAverage_posDef {I J : Type*} [Fintype J] [DecidableEq J]
    (e : Equiv.Perm I) (B : I → Matrix J J ℂ) (hB : ∀ i, (B i).PosDef) (i : I) :
    (frameMassThreePointAverage e B i).PosDef :=
  (((hB (e.symm i)).add (hB i)).add (hB (e i))).smul
    (Complex.pos_iff.mpr ⟨by norm_num,by norm_num⟩)

def frameMassAction {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B C : I → Matrix J J ℂ) : ℝ :=
  ∑ i, (Real.log (C i).det.re - Real.log (B i).det.re)

def frameMassMarkedAction {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B C : I → Matrix J J ℂ) (q : ℝ) : ℝ :=
  frameMassAction B C + q * ∑ i, ((B i * (C i)⁻¹).trace.re - Fintype.card J)

theorem frameMassMarkedAction_lower_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (B C : I → Matrix J J ℂ) (hB : ∀ i, (B i).PosDef) (hC : ∀ i, (C i).PosDef)
    {q : ℝ} (hq : 0 ≤ q) :
    (1-q) * frameMassAction B C ≤ frameMassMarkedAction B C q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    log_det_re_sub_le_trace_mul_inv_sub_card (B i) (C i) (hB i) (hC i)
  have he : (∑ i, (Real.log (B i).det.re - Real.log (C i).det.re)) = -frameMassAction B C := by
    rw [frameMassAction,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (neg_sub _ _).symm
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h hq
  unfold frameMassMarkedAction
  linarith only [hh,mul_neg q (frameMassAction B C),sub_mul 1 q (frameMassAction B C)]

theorem frameMassAction_threePoint_nonneg {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (e : Equiv.Perm I) (B : I → Matrix J J ℂ) (hB : ∀ i, (B i).PosDef) :
    0 ≤ frameMassAction B (frameMassThreePointAverage e B) := by
  let f (i : I) := Real.log (B i).det.re
  let C := frameMassThreePointAverage e B
  have hSite (i : I) : (f (e.symm i) + f i + f (e i))/3 ≤ Real.log (C i).det.re := by
    let M : Fin 3 → Matrix J J ℂ := ![B (e.symm i), B i, B (e i)]
    have hM (a : Fin 3) : (M a).PosDef := by fin_cases a <;> exact hB _
    have hp : ∑ _ : Fin 3, (1/3 : ℝ) = 1 := by simp
    have he : ∑ a : Fin 3, (↑(1/3 : ℝ) : ℂ) • M a = C i := by
      simp [Fin.sum_univ_succ,M,C,frameMassThreePointAverage,smul_add,add_assoc]
    have hh := sum_mul_log_det_re_le_log_det_re_weighted_sum M hM (fun _ ↦ 1/3)
      (fun _ ↦ by norm_num) hp (C i) (frameMassThreePointAverage_posDef e B hB i) he
    simp [Fin.sum_univ_succ,M,f] at hh ⊢
    linarith only [hh]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hSite i
  have hPerm (s : Equiv.Perm I) : (∑ i, f (s i)) = ∑ i, f i := Equiv.sum_comp s f
  have hh : (∑ i, (f (e.symm i) + f i + f (e i))/3) = ∑ i, f i := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib,hPerm]
    ring
  rw [hh] at hSum
  unfold frameMassAction
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.mpr hSum

end NHBandPoisson
