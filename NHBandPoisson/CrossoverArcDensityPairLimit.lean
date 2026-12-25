module

public import NHBandPoisson.CrossoverArcDensityJensen

/-! The finite root measure has the expected window count as its
mass, so an integrated moment envelope passes to the paper's pair bound. -/

@[expose] public noncomputable section

open MeasureTheory Filter Polynomial Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem crossoverRingArcWindowRootMeasure_mass_eq_expectedCount
    {W l : ℕ} (hW : 0<W) (A : Finset (Fin l)) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    {D : Set ℂ} (hD : MeasurableSet D) :
    crossoverRingArcWindowRootMeasure (W:=W) A a ε D univ=
      ∫⁻ X,(crossoverArcWindowEquationCount A X a ε D:ℝ≥0∞) ∂matrixLaw W l := by
  classical
  let F : BandMatrix W l × ℂ→ℝ≥0∞ := fun _ ↦ 1
  let p (X : BandMatrix W l) := crossoverRingArcPencilPolynomial A X a ε
  let ν := crossoverRingArcWindowRootMeasure (W:=W) A a ε D
  change ν univ=_
  rw [← lintegral_one,lintegral_crossoverRingArcWindowRootMeasure A a ε hD F measurable_const]
  have hp : ∀ᵐ X ∂matrixLaw W l,(p X).Separable := by
    let S := A.product (Finset.univ : Finset (Fin W))
    have hh := ae_crossoverWeightedPencilPolynomial_degree_separable hW S
      (fun i ↦ -ε*a i.1) (fun _ ↦ -ε) (fun _ _ ↦ neg_ne_zero.mpr hε)
    exact hh.mono fun _ hx ↦ hx.2
  apply lintegral_congr_ae
  filter_upwards [hp] with X hSep
  let G (z : ℂ) := (Prod.snd ⁻¹' D).indicator F (X,z)
  change (∑' z : crossoverArcSimpleRoots (p X),G z)=_
  let e : crossoverArcSimpleRoots (p X)≃(p X).roots.toFinset :=
    Equiv.subtypeEquivRight (fun z ↦ (Set.ext_iff.mp (crossoverArcSimpleRoots_eq_roots _ hSep)) z)
  have hG (z : ℂ) : G z=if z∈D then 1 else 0 := by
    by_cases hz : z∈D <;> simp [G,F,hz]
  calc
    _ = ∑' z : (p X).roots.toFinset,G z := e.tsum_eq _
    _ = ∑ z : (p X).roots.toFinset,G z := tsum_fintype _
    _ = ∑ z∈(p X).roots.toFinset,G z := Finset.sum_coe_sort _ G
    _ = _ := by
      rw [crossoverArcWindowEquationCount_eq_windowRoots_card A X a ε D hSep.ne_zero]
      change _=((crossoverArcWindowRoots (p X) D).card:ℝ≥0∞)
      simp only [hG,← Finset.sum_filter,crossoverArcWindowRoots,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem eventually_crossoverArcPair_le_of_windowJensen
    {α : Type*} {f : Filter α} (pair : α→ℝ≥0∞)
    (P C : α→ℝ) {P₀ C₀ : ℝ} (hP₀ : 0<P₀) (hC₀ : 0<C₀)
    (hP : Tendsto P f (𝓝 P₀)) (hC : Tendsto C f (𝓝 C₀))
    (hpair : ∀ᶠ j in f,pair j≤ENNReal.ofReal (P j*(Real.log (C j/P j)/(2*Real.log 2)))) :
    ∀ η>0,∀ᶠ j in f,pair j≤ENNReal.ofReal (P₀*(Real.log (C₀/P₀)/(2*Real.log 2))+η) := by
  intro η hη
  have hRatio : Tendsto (fun j ↦ C j/P j) f (𝓝 (C₀/P₀)) := hC.div hP hP₀.ne'
  have hLog : Tendsto (fun j ↦ Real.log (C j/P j)) f (𝓝 (Real.log (C₀/P₀))) :=
    (Real.continuousAt_log (div_pos hC₀ hP₀).ne').tendsto.comp hRatio
  have hF := hP.mul (hLog.div_const (2*Real.log 2))
  have hLt : ∀ᶠ j in f,P j*(Real.log (C j/P j)/(2*Real.log 2))<
      P₀*(Real.log (C₀/P₀)/(2*Real.log 2))+η :=
    (tendsto_order.1 hF).2 _ (lt_add_of_pos_right _ hη)
  filter_upwards [hpair,hLt] with j hj hj'
  exact hj.trans (ENNReal.ofReal_le_ofReal hj'.le)

theorem crossoverArcWindowJensenValue_eq_paperBound
    {d T v δ : ℝ} (hd : 0<d) (hv : 0<v) :
    let P := d*v/Real.pi
    let C := P*Real.exp (4*δ^2*(d+T*d^2/6))
    P*(Real.log (C/P)/(2*Real.log 2))=(2*v*δ^2/(Real.pi*Real.log 2))*d*(d+T*d^2/6) := by
  intro P C
  have hP : 0<P := by dsimp only [P]; positivity
  have hc : C/P=Real.exp (4*δ^2*(d+T*d^2/6)) := by unfold C; exact mul_div_cancel_left₀ _ hP.ne'
  rw [hc,Real.log_exp]
  unfold P
  ring

end NHBandPoisson
