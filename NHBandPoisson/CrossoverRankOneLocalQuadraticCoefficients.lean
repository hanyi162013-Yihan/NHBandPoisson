module

public import NHBandPoisson.CrossoverRankOneLocalCoefficients
public import NHBandPoisson.CrossoverRankOneRegularRadials
public import NHBandPoisson.CrossoverLocalQuadraticTaylor

/-! Second-order Taylor coefficients for the nine scalar terms of the
rank-one regular determinant, uniformly on the closed bulk parameter disk. -/

@[expose] public noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

/-- Scalar readouts of the two local means and the four covariance blocks. -/
def crossoverRankOneRealLocalCoefficients (p x : ℝ) : Fin 6 → ℝ :=
  let g := Real.exp (-p/2)
  let h := Real.exp (x/2)
  let s := g^2+1+h^2
  ![g/s,-h^2/s,(1+h^2)/(3*s),g*h^2/(3*s),g*h^2/(3*s),h^2*(1+g^2)/(3*s)]

/-- The entries use positive increments at the previous, current and
next sites, and angular increments at the previous and current sites. -/
def crossoverRankOneRegularCoefficients (z : ℂ × (Fin 5 → ℝ)) : Fin 9 → ℂ :=
  let a := z.1
  let v := z.2
  let A := crossoverRankOneRealLocalCoefficients (v 0) (v 1)
  let B := crossoverRankOneRealLocalCoefficients (v 1) (v 2)
  let V := Complex.exp (-Complex.I*(v 4:ℂ))
  ![1-(Complex.normSq a:ℂ)/crossoverRankOneAngularFactor (v 3) (v 4),
    a*(A 0:ℂ),a*(A 1:ℂ),-star a*(B 0:ℂ)*V,-star a*(A 1:ℂ),
    (B 2:ℂ)*V,(A 5:ℂ),(B 3:ℂ)*V,(A 4:ℂ)]

private theorem contDiff_crossoverRankOneRealLocalCoefficients (p x : (ℂ × (Fin 5 → ℝ)) → ℝ)
    (hp : ContDiff ℝ 3 p) (hx : ContDiff ℝ 3 x) (j : Fin 6) :
    ContDiff ℝ 3 (fun z ↦ crossoverRankOneRealLocalCoefficients (p z) (x z) j) := by
  let g (z) := Real.exp (-p z/2)
  let h (z) := Real.exp (x z/2)
  let s (z) := (g z)^2+1+(h z)^2
  have hg : ContDiff ℝ 3 g := by unfold g; fun_prop
  have hh : ContDiff ℝ 3 h := by unfold h; fun_prop
  have hs : ContDiff ℝ 3 s := by unfold s; fun_prop
  have hds : ContDiff ℝ 3 (fun z ↦ 3*s z) := by fun_prop
  have hS (z) : s z≠0 := (show 0<s z by unfold s; positivity).ne'
  have hD (z) : 3*s z≠0 := mul_ne_zero (by norm_num) (hS z)
  fin_cases j
  · exact hg.div hs hS
  · exact ((hh.pow 2).neg).div hs hS
  · exact (contDiff_const.add (hh.pow 2)).div hds hD
  · exact (hg.mul (hh.pow 2)).div hds hD
  · exact (hg.mul (hh.pow 2)).div hds hD
  · exact ((hh.pow 2).mul (contDiff_const.add (hg.pow 2))).div hds hD

theorem contDiffAt_crossoverRankOneRegularCoefficients (z : ℂ × (Fin 5 → ℝ))
    (hz : ‖z.2‖≤1) : ContDiffAt ℝ 3 crossoverRankOneRegularCoefficients z := by
  have hv (j : Fin 5) : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ z.2 j) := by fun_prop
  have hA (j : Fin 6) : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦
      (crossoverRankOneRealLocalCoefficients (z.2 0) (z.2 1) j:ℂ)) := by
    have h := contDiff_crossoverRankOneRealLocalCoefficients _ _ (hv 0) (hv 1) j
    exact Complex.ofRealCLM.contDiff.comp h
  have hB (j : Fin 6) : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦
      (crossoverRankOneRealLocalCoefficients (z.2 1) (z.2 2) j:ℂ)) := by
    have h := contDiff_crossoverRankOneRealLocalCoefficients _ _ (hv 1) (hv 2) j
    exact Complex.ofRealCLM.contDiff.comp h
  have hOfReal (j : Fin 5) : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ (z.2 j:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hv j)
  have hV : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ Complex.exp (-Complex.I*(z.2 4:ℂ))) := by
    have h := hOfReal 4
    fun_prop
  have hT : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ crossoverRankOneAngularFactor (z.2 3) (z.2 4)) := by
    have h₃ := hOfReal 3
    have h₄ := hOfReal 4
    unfold crossoverRankOneAngularFactor
    fun_prop
  have hN : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ (Complex.normSq z.1:ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    have hr := Complex.reCLM.contDiff.comp (contDiff_fst (𝕜:=ℝ) (n:=3) (F:=Fin 5 → ℝ))
    have hi := Complex.imCLM.contDiff.comp (contDiff_fst (𝕜:=ℝ) (n:=3) (F:=Fin 5 → ℝ))
    exact (hr.mul hr).add (hi.mul hi)
  have hT₀ : crossoverRankOneAngularFactor (z.2 3) (z.2 4)≠0 := by
    have hAbs (j : Fin 5) : |z.2 j|≤1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans hz
    intro h
    have hb := norm_crossoverRankOneAngularFactor_sub_one_le (z.2 3) (z.2 4)
    rw [h,zero_sub,norm_neg,norm_one] at hb
    linarith [hAbs 3,hAbs 4]
  have hStar : ContDiff ℝ 3 (fun z : ℂ × (Fin 5 → ℝ) ↦ -(star z.1)) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).neg
  rw [contDiffAt_pi]
  intro j
  fin_cases j
  · change ContDiffAt ℝ 3 (fun x : ℂ × (Fin 5 → ℝ) ↦
        1-(Complex.normSq x.1:ℂ)/crossoverRankOneAngularFactor (x.2 3) (x.2 4)) z
    have hi := hT.contDiffAt.fun_inv hT₀
    simpa only [div_eq_mul_inv] using contDiffAt_const.sub (hN.contDiffAt.mul hi)
  · exact (contDiff_fst.mul (hA 0)).contDiffAt
  · exact (contDiff_fst.mul (hA 1)).contDiffAt
  · exact ((hStar.mul (hB 0)).mul hV).contDiffAt
  · exact (hStar.mul (hA 1)).contDiffAt
  · exact ((hB 2).mul hV).contDiffAt
  · exact (hA 5).contDiffAt
  · exact ((hB 3).mul hV).contDiffAt
  · exact (hA 4).contDiffAt

theorem exists_crossoverRankOneRegularCoefficients_quadratic_error_le :
    ∃ C : ℝ, 0≤C ∧ ∀ (a : ℂ) (v : Fin 5 → ℝ), ‖a‖≤1 → ‖v‖≤1 →
      ‖crossoverRankOneRegularCoefficients (a,v)-
        crossoverLocalQuadraticTaylor crossoverRankOneRegularCoefficients (a,0) (0,v)‖≤C*‖v‖^3 := by
  let K := Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:Fin 5 → ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC, H⟩ := exists_crossoverLocalQuadraticTaylor_error_le
    crossoverRankOneRegularCoefficients K hK (fun z hz ↦
      contDiffAt_crossoverRankOneRegularCoefficients z (by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hz.2))
  refine ⟨C,hC,fun a v ha hv ↦ ?_⟩
  have hs (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (a,0)+t • ((0:ℂ),v)∈K := by
    change a+t • (0:ℂ)∈Metric.closedBall 0 1 ∧ 0+t • v∈Metric.closedBall 0 1
    simp only [smul_zero,add_zero,zero_add,Metric.mem_closedBall,dist_zero_right]
    refine ⟨ha, (norm_smul_le _ _).trans ?_⟩
    rw [Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  simpa only [Prod.mk_add_mk,add_zero,zero_add,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg v)] using H (a,0) (0,v) hs

def crossoverRankOneRegularLinearCoefficients (a : ℂ) (v : Fin 5 → ℝ) : Fin 9 → ℂ :=
  fderiv ℝ crossoverRankOneRegularCoefficients (a,0) (0,v)

def crossoverRankOneRegularQuadraticCoefficients (a : ℂ) (v : Fin 5 → ℝ) : Fin 9 → ℂ :=
  (1/2:ℝ) • iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients (a,0) (fun _ ↦ (0,v))

theorem exists_crossoverRankOneRegularTaylorCoefficients_norm_le :
    ∃ C : ℝ, 1≤C ∧ ∀ (a : ℂ) (v : Fin 5 → ℝ), ‖a‖≤1 →
      ‖crossoverRankOneRegularLinearCoefficients a v‖≤C*‖v‖ ∧
      ‖crossoverRankOneRegularQuadraticCoefficients a v‖≤C*‖v‖^2 := by
  let K := Metric.closedBall (0:ℂ) 1 ×ˢ ({0}:Set (Fin 5 → ℝ))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_singleton
  have hD (x) (hx : x∈K) : ContDiffAt ℝ 3 crossoverRankOneRegularCoefficients x := by
    have hx' : x.2=0 := hx.2
    exact contDiffAt_crossoverRankOneRegularCoefficients x (by simp [hx'])
  obtain ⟨C₁,h₁⟩ := hK.exists_bound_of_continuousOn
    (f:=fderiv ℝ crossoverRankOneRegularCoefficients)
    (fun x hx ↦ ((hD x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  obtain ⟨C₂,h₂⟩ := hK.exists_bound_of_continuousOn
    (f:=iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients)
    (fun x hx ↦ ((hD x hx).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt)
  let C := max 1 (max C₁ C₂)
  refine ⟨C,le_max_left ..,?_⟩
  intro a v ha
  have hx : (a,0)∈K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using ha,rfl⟩
  have hv : ‖((0:ℂ),v)‖=‖v‖ := by simp
  have hh₁ : C₁≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hh₂ : C₂≤C := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · unfold crossoverRankOneRegularLinearCoefficients
    exact ((fderiv ℝ crossoverRankOneRegularCoefficients (a,0)).le_opNorm (0,v)).trans
      (by rw [hv]; gcongr; exact (h₁ _ hx).trans hh₁)
  · unfold crossoverRankOneRegularQuadraticCoefficients
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    have h := (iteratedFDeriv ℝ 2 crossoverRankOneRegularCoefficients (a,0)).le_opNorm (fun _ ↦ (0,v))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hv] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((h₂ _ hx).trans hh₂) (sq_nonneg _))

end NHBandPoisson
