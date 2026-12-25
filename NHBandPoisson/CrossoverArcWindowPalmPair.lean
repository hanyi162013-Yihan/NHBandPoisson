module

public import NHBandPoisson.CrossoverArcShiftPalmMeasure

/-! The finite arc-pencil pair count is bounded by the Campbell
integral of its moving companion-disk count. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_crossoverRingArcWindowFactorial_le_shiftPalm {W l : ℕ} (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0)
    {D : Set ℂ} (hD : IsCompact D) {δ : ℝ} (hDiam : ∀ u∈D,∀ v∈D,‖v-u‖≤δ) :
    let n (A : BandMatrix W l) := crossoverArcWindowEquationCount arc A a ε D
    (∫⁻ A,((n A*(n A-1):ℕ):ℝ≥0∞) ∂matrixLaw W l)≤
      ∫⁻ u in D,∫⁻ A,(crossoverArcCompanionEquationCount arc A a ε u δ:ℝ≥0∞)
        ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u := by
  classical
  intro n
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let G (x : BandMatrix W l × ℂ) := (crossoverArcCompanionEquationCount arc x.1 a ε x.2 δ:ℝ≥0∞)
  let F := (Prod.snd ⁻¹' D).indicator G
  have hF : Measurable F := ((Measurable.of_discrete (f:=fun n : ℕ ↦ (n:ℝ≥0∞))).comp
    (measurable_crossoverArcCompanionEquationCount arc a ε δ)).indicator
      (measurable_snd hD.measurableSet)
  let S := arc.product (Finset.univ : Finset (Fin W))
  have hSep : ∀ᵐ A ∂matrixLaw W l,(p A).Separable := by
    have h := ae_crossoverWeightedPencilPolynomial_degree_separable hW S
      (fun i ↦ -ε*a i.1) (fun _ ↦ -ε) (fun _ _ ↦ neg_ne_zero.mpr hε)
    exact h.mono fun _ hA ↦ hA.2
  have hBound : ∀ᵐ A ∂matrixLaw W l, ((n A*(n A-1):ℕ):ℝ≥0∞)≤
      ∑' u : crossoverArcSimpleRoots (p A),F (A,u) := by
    filter_upwards [hSep] with A hSepA
    have hEq : n A=(crossoverArcWindowRoots (p A) D).card :=
      crossoverArcWindowEquationCount_eq_windowRoots_card arc A a ε D hSepA.ne_zero
    have hComp := crossoverArcWindowFactorialCount_le_companion hSepA hDiam
    have hRoot (u : ℂ) (hu : u∈(p A).roots.toFinset) : (p A).eval u=0 :=
      (Polynomial.mem_roots hSepA.ne_zero).mp (Multiset.mem_toFinset.mp hu)
    have hCompEq : (∑ u∈crossoverArcWindowRoots (p A) D,
        crossoverArcDiskRootCount δ (crossoverArcPinnedCompanionPolynomial (p A) u))=
        ∑ u∈(p A).roots.toFinset,(if u∈D then crossoverArcCompanionEquationCount arc A a ε u δ else 0) := by
      rw [crossoverArcWindowRoots,← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u hu
      exact (crossoverArcCompanionEquationCount_eq_diskRootCount arc A a ε u δ
        hSepA (hRoot u (Finset.mem_filter.mp hu).1)).symm
    rw [hCompEq,← hEq] at hComp
    have hSum : (∑' u : crossoverArcSimpleRoots (p A),F (A,u))=
        ∑ u∈(p A).roots.toFinset,F (A,u) := by
      let e : crossoverArcSimpleRoots (p A)≃(p A).roots.toFinset :=
        Equiv.subtypeEquivRight (fun u ↦ (Set.ext_iff.mp (crossoverArcSimpleRoots_eq_roots _ hSepA)) u)
      calc
        _ = ∑' u : (p A).roots.toFinset,F (A,u) := e.tsum_eq _
        _ = ∑ u : (p A).roots.toFinset,F (A,u) := tsum_fintype _
        _ = _ := Finset.sum_coe_sort _ (fun u : ℂ ↦ F (A,u))
    rw [hSum]
    have hCast : ((∑ u∈(p A).roots.toFinset,
        (if u∈D then crossoverArcCompanionEquationCount arc A a ε u δ else 0) : ℕ):ℝ≥0∞)=
        ∑ u∈(p A).roots.toFinset,F (A,u) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u∈D <;> simp [F,G,hu]
    rw [← hCast]
    exact_mod_cast hComp
  refine (lintegral_mono_ae hBound).trans_eq ?_
  rw [lintegral_crossoverRingArcRootSum_eq_shiftPalmMeasure hW arc hArc a hε F hF,
    ← lintegral_indicator hD.measurableSet]
  apply lintegral_congr
  intro u
  by_cases hu : u∈D <;> simp [F,G,hu]

end NHBandPoisson
