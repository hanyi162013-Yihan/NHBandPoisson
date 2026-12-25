module

public import NHBandPoisson.GrowingDensityLocalTilt
public import NHBandPoisson.CrossoverLocalTaylorBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! The local radial tilt has a uniform Taylor expansion on the good
increment box, with each error proportional to the squared radius. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace NHBandPoisson

def growingDensityTiltLinear (q a b : ℝ) : ℝ := q*(a-b)/3

def growingDensityTiltQuadratic (q a b : ℝ) : ℝ := -(q/18)*(a^2+4*a*b+b^2)

private def growingDensityTiltEval (p : ℝ×ℝ) : ℝ :=
  3/(1+Real.exp (-p.1)+Real.exp p.2)

private theorem contDiff_growingDensityTiltEval : ContDiff ℝ 3 growingDensityTiltEval := by
  have hl : ContDiff ℝ 3 (fun p : ℝ×ℝ ↦ Real.exp (-p.1)) :=
    Real.contDiff_exp.comp contDiff_fst.neg
  have hr : ContDiff ℝ 3 (fun p : ℝ×ℝ ↦ Real.exp p.2) :=
    Real.contDiff_exp.comp contDiff_snd
  exact contDiff_const.div ((contDiff_const.add hl).add hr) (fun _ ↦ by positivity)

private theorem growingDensityTiltTaylor_two (a b : ℝ) :
    crossoverLocalTaylor 2 growingDensityTiltEval 0 (a,b) =
      1+growingDensityTiltLinear 1 a b+growingDensityTiltQuadratic 1 a b := by
  let d : ℝ×ℝ := (a,b)
  let line (s : ℝ) := s • d
  have hline (s : ℝ) : HasDerivAt line d s := by
    simpa only [line,one_smul] using (hasDerivAt_id' s).smul_const d
  have hdc : deriv line = fun _ ↦ d := funext fun s ↦ (hline s).deriv
  have hline₀ : line 0=0 := zero_smul _ _
  have hline₂ : ContDiffAt ℝ 2 line 0 := by unfold line; fun_prop
  have heval : growingDensityTiltEval ∘ line = growingDensityLocalTilt 1 a b := by
    funext s
    simp [growingDensityTiltEval,line,d,growingDensityLocalTilt,smul_eq_mul,mul_comm]
  have hf := (contDiff_growingDensityTiltEval.differentiable (by decide) (line 0)).hasFDerivAt
  have hfirst := hf.comp_hasDerivAt 0 (hline 0)
  rw [hline₀,heval] at hfirst
  have hfirst' := hfirst.unique (hasDerivAt_growingDensityLocalTilt_flat 1 a b)
  have h2 : ContDiff ℝ 2 growingDensityTiltEval := contDiff_growingDensityTiltEval.of_le (by decide)
  have hsecond := iteratedDeriv_vcomp_two (h2.contDiffAt (x:=line 0)) hline₂
  have hdl2 : iteratedDeriv 2 line 0=0 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hdc,deriv_const]
  have hreal2 : iteratedDeriv 2 (growingDensityTiltEval ∘ line) 0=-(1/9)*(a^2+4*a*b+b^2) := by
    rw [heval]
    change iteratedDeriv (1+1) (growingDensityLocalTilt 1 a b) 0=_
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact (hasDerivAt_deriv_growingDensityLocalTilt_flat 1 a b).deriv
  rw [hreal2,hline₀,hdc,hdl2,map_zero,add_zero] at hsecond
  change crossoverLocalTaylor 2 growingDensityTiltEval 0 d=_
  unfold crossoverLocalTaylor
  norm_num [Finset.sum_range_succ,iteratedFDeriv_zero_apply,growingDensityTiltEval]
  rw [hfirst',← hsecond]
  unfold growingDensityTiltLinear growingDensityTiltQuadratic
  ring

theorem abs_growingDensityTiltLinear_le {q K a b : ℝ} (hq : 0≤q)
    (ha : |a|≤K) (hb : |b|≤K) :
    |growingDensityTiltLinear q a b|≤(2/3)*q*K := by
  unfold growingDensityTiltLinear
  rw [abs_div,abs_mul,abs_of_nonneg hq,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  have h : |a-b|≤2*K := (abs_sub _ _).trans (by linarith)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hq)
    (by norm_num)).trans_eq ?_
  ring

theorem abs_growingDensityTiltQuadratic_le {q K a b : ℝ} (hq : 0≤q) (hK : 0≤K)
    (ha : |a|≤K) (hb : |b|≤K) :
    |growingDensityTiltQuadratic q a b|≤q*K^2/3 := by
  unfold growingDensityTiltQuadratic
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤q/18)]
  have h1 : |a^2|≤K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h2 : |b^2|≤K^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h3 : |4*a*b|≤4*K^2 := by
    rw [show 4*a*b=4*(a*b) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_mul,pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb (abs_nonneg _) hK) (by norm_num)
  have h : |a^2+4*a*b+b^2|≤|a^2|+|4*a*b|+|b^2| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.trans (show |a^2|+|4*a*b|+|b^2|≤6*K^2 by linarith))
    (by positivity)).trans_eq ?_
  ring

/-- Uniform first and third order remainder bounds with the radius
factor preserved up to and including the center. -/
theorem exists_growingDensityLocalTilt_taylor_error :
    ∃ C ≥ (0:ℝ), ∀ (q a b η : ℝ), 0≤q → 0≤η → η≤1 → |a|≤η → |b|≤η →
      |growingDensityLocalTilt q a b 1-q|≤(C+1)*q*η ∧
      |growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
        growingDensityTiltQuadratic q a b|≤C*q*η^3 := by
  let K : Set (ℝ×ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  obtain ⟨C,hC,hT⟩ := exists_crossoverLocalTaylor_error_le 2 growingDensityTiltEval K
    (isCompact_Icc.prod isCompact_Icc) (fun _ _ ↦ contDiff_growingDensityTiltEval.contDiffAt)
  refine ⟨C,hC,?_⟩
  intro q a b η hq hη hη₁ ha hb
  have hSeg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (0:ℝ×ℝ)+s • (a,b)∈K := by
    have h (z : ℝ) (hz : |z|≤η) : s*z∈Icc (-1:ℝ) 1 := by
      apply abs_le.mp
      rw [abs_mul,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hz.trans hη₁)
    simpa [K,smul_eq_mul] using (show (s*a,s*b)∈K from ⟨h a ha,h b hb⟩)
  have h := hT 0 (a,b) hSeg
  rw [zero_add,growingDensityTiltTaylor_two,Real.norm_eq_abs,← sub_sub,← sub_sub,
    Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have hEta := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left |a| |b|)) (max_le ha hb) 3) hC)
  have hRes : growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
      growingDensityTiltQuadratic q a b =
      q*(growingDensityTiltEval (a,b)-1-growingDensityTiltLinear 1 a b-
        growingDensityTiltQuadratic 1 a b) := by
    unfold growingDensityLocalTilt growingDensityTiltEval growingDensityTiltLinear growingDensityTiltQuadratic
    simp only [mul_one]
    ring
  have hCubic : |growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
      growingDensityTiltQuadratic q a b|≤C*q*η^3 := by
    rw [hRes,abs_mul,abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left hEta hq).trans_eq (by ring)
  refine ⟨?_,hCubic⟩
  have hLin := abs_growingDensityTiltLinear_le hq ha hb
  have hQuad := abs_growingDensityTiltQuadratic_le hq hη ha hb
  have hη2 : η^2≤η := by nlinarith
  have hη3 : η^3≤η := (show η^3≤η^2 by
    rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hη₁).trans hη2
  calc
    |growingDensityLocalTilt q a b 1-q| ≤
        |growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
          growingDensityTiltQuadratic q a b|+
          |growingDensityTiltLinear q a b|+|growingDensityTiltQuadratic q a b| := by
      have heq : growingDensityLocalTilt q a b 1-q =
          (growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
            growingDensityTiltQuadratic q a b+growingDensityTiltQuadratic q a b)+
              growingDensityTiltLinear q a b := by ring
      conv_lhs => rw [heq]
      linarith [abs_add_le (growingDensityLocalTilt q a b 1-q-
        growingDensityTiltLinear q a b-growingDensityTiltQuadratic q a b)
          (growingDensityTiltQuadratic q a b),
        abs_add_le (growingDensityLocalTilt q a b 1-q-growingDensityTiltLinear q a b-
          growingDensityTiltQuadratic q a b+growingDensityTiltQuadratic q a b)
            (growingDensityTiltLinear q a b)]
    _ ≤ C*q*η^3+(2/3)*q*η+q*η^2/3 := add_le_add (add_le_add hCubic hLin) hQuad
    _ ≤ (C+1)*q*η := by
      have h := mul_le_mul_of_nonneg_left hη3 (mul_nonneg hC hq)
      have h' := mul_le_mul_of_nonneg_left hη2 hq
      linarith

theorem growingDensityLocalTilt_nonneg_and_le {q : ℝ} (hq : 0≤q) (a b : ℝ) :
    0≤growingDensityLocalTilt q a b 1 ∧ growingDensityLocalTilt q a b 1≤3*q := by
  have h : 1≤1+Real.exp (-a*1)+Real.exp (b*1) := by
    linarith [Real.exp_nonneg (-a*1),Real.exp_nonneg (b*1)]
  exact ⟨by unfold growingDensityLocalTilt; positivity,
    div_le_self (by positivity) h⟩

end NHBandPoisson
