module

public import NHBandPoisson.GrowingDensityInteriorScore
public import NHBandPoisson.CrossoverLocalTaylorBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! The homogeneous interior score has a cubic Taylor error uniformly
on the parameter and increment box used for the growing-width density. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace NHBandPoisson

private abbrev InteriorScoreArgs := ℝ × ℝ × ℝ × ℝ

private def interiorScoreEval (p : InteriorScoreArgs) : ℝ :=
  localScore p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem contDiff_interiorScoreEval : ContDiff ℝ 3 interiorScoreEval := by
  have hResponse (f g : InteriorScoreArgs→ℝ)
      (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) :
      ContDiff ℝ 3 (fun p ↦ bondResponse p.1 (Real.exp (f p)) (Real.exp (g p))) := by
    let D (p : InteriorScoreArgs) := 1+Real.exp (f p)+Real.exp (g p)
    have hE := Real.contDiff_exp.comp hf
    have hD : ContDiff ℝ 3 D := (contDiff_const.add hE).add (Real.contDiff_exp.comp hg)
    have hD₀ (p : InteriorScoreArgs) : D p≠0 := by unfold D; positivity
    have hq : ContDiff ℝ 3 (fun p : InteriorScoreArgs ↦ 3*p.1) := contDiff_const.mul contDiff_fst
    exact (hE.div hD hD₀).mul (contDiff_const.sub (hq.div hD hD₀))
  have hu : ContDiff ℝ 3 (fun p : InteriorScoreArgs ↦ p.2.1) := by fun_prop
  have hv : ContDiff ℝ 3 (fun p : InteriorScoreArgs ↦ p.2.2.1) := by fun_prop
  have hw : ContDiff ℝ 3 (fun p : InteriorScoreArgs ↦ p.2.2.2) := by fun_prop
  exact (hResponse _ _ hv hu.neg).sub (hResponse _ _ hv.neg hw)

private theorem interiorScoreTaylor_two (q u v w : ℝ) :
    crossoverLocalTaylor 2 interiorScoreEval (q,0) (0,u,v,w) =
      2*(1-q)/3*v+(2*q-1)/9*((v-u)+(v-w))+(w-u)*(u+w-2*v)/54 := by
  let a : InteriorScoreArgs := (q,0)
  let d : InteriorScoreArgs := (0,u,v,w)
  let line (t : ℝ) := a + t • d
  have hl (t : ℝ) : HasDerivAt line d t := by
    simpa only [line,one_smul] using ((hasDerivAt_id' t).smul_const d).const_add a
  have hdc : deriv line = fun _ ↦ d := funext fun t ↦ (hl t).deriv
  have hline0 : line 0=a := by simp [line]
  have hline2 : ContDiffAt ℝ 2 line 0 := by
    unfold line
    fun_prop
  have heval : interiorScoreEval ∘ line =
      fun t ↦ localScore q (t*u) (t*v) (t*w) := by
    funext t
    simp [interiorScoreEval,line,a,d,smul_eq_mul]
  have hdiff := (contDiff_interiorScoreEval.differentiable (by decide) (line 0)).hasFDerivAt
  have hfirst := hdiff.comp_hasDerivAt 0 (hl 0)
  rw [hline0,heval] at hfirst
  have hfirst' := hfirst.unique (hasDerivAt_localScoreAlong_zero q u v w)
  have h2 : ContDiff ℝ 2 interiorScoreEval :=
    contDiff_interiorScoreEval.of_le (by decide)
  have hsecond := iteratedDeriv_vcomp_two (h2.contDiffAt (x:=line 0)) hline2
  have hdl2 : iteratedDeriv 2 line 0 = 0 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hdc,deriv_const]
  have hreal2 : iteratedDeriv 2 (interiorScoreEval ∘ line) 0 =
      (w-u)*(u+w-2*v)/27 := by
    rw [heval,show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    exact (hasDerivAt_deriv_growingDensityInteriorScore_flat q u v w).deriv
  rw [hreal2,hline0,hdc,hdl2,map_zero,add_zero] at hsecond
  change crossoverLocalTaylor 2 interiorScoreEval a d=_
  unfold crossoverLocalTaylor
  norm_num [Finset.sum_range_succ,iteratedFDeriv_zero_apply,interiorScoreEval,a,localScore]
  change fderiv ℝ interiorScoreEval a d +
    (1/2)*iteratedFDeriv ℝ 2 interiorScoreEval a (fun _ ↦ d) = _
  rw [hfirst',← hsecond]
  ring

/-- Taylor expansion of the exact local score, uniformly for the
energy parameter in `[0,1]` and increments bounded by `η ≤ 1`. -/
theorem exists_growingDensityInteriorScore_cubic_error :
    ∃ C ≥ (0:ℝ), ∀ (q u v w η : ℝ), 0≤q → q≤1 → 0≤η → η≤1 →
      |u|≤η → |v|≤η → |w|≤η →
      |localScore q u v w -
        (2*(1-q)/3*v+(2*q-1)/9*((v-u)+(v-w))) - (w-u)*(u+w-2*v)/54| ≤ C*η^3 := by
  let K : Set InteriorScoreArgs :=
    Icc (0:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C,hC,ht⟩ := exists_crossoverLocalTaylor_error_le 2 interiorScoreEval K hK
    (fun _ _ ↦ contDiff_interiorScoreEval.contDiffAt)
  refine ⟨C,hC,?_⟩
  intro q u v w η hq hq₁ hη hη₁ hu hv hw
  let d : InteriorScoreArgs := (0,u,v,w)
  have hd : ‖d‖≤η := by
    simpa only [d,Prod.norm_def,norm_zero,Real.norm_eq_abs,max_le_iff] using ⟨hη,hu,hv,hw⟩
  have hmul (t z : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hz : |z|≤η) : t*z ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hz.trans hη₁)
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (q,0) + t • d ∈ K := by
    simpa [K,d,smul_eq_mul] using
      (show (q,t*u,t*v,t*w) ∈ K from
        ⟨⟨hq,hq₁⟩,hmul t u ht hu,hmul t v ht hv,hmul t w ht hw⟩)
  have h := ht (q,0) d hseg
  rw [interiorScoreTaylor_two] at h
  have heval : interiorScoreEval ((q,0)+d)=localScore q u v w := by
    simp [interiorScoreEval,d]
  rw [heval,Real.norm_eq_abs,← sub_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 3) hC)

end NHBandPoisson
