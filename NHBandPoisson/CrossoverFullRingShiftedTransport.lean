module

public import NHBandPoisson.CrossoverArcExpectedCountComparison
public import NHBandPoisson.CrossoverArcShiftedCountTransport

/-! Use the same Gaussian matrix and disk shifts to couple the
piecewise shifted full ring to the independent arc shift law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {W L : ℕ} {I J : Type*} [Fintype I] [Fintype J]

theorem continuous_crossoverArcShiftProfile (B : J→Finset (Fin L)) (b : Fin L) :
    Continuous (fun t : J→ℂ ↦ crossoverArcShiftProfile B t b) := by
  unfold crossoverArcShiftProfile
  apply continuous_finsetSum
  intro j _
  by_cases h : b∈B j
  · simpa only [h,ite_true] using (continuous_apply j : Continuous (fun t : J→ℂ ↦ t j))
  · simpa only [h,ite_false] using (continuous_const : Continuous (fun _ : J→ℂ ↦ (0:ℂ)))

theorem measurable_crossoverFullRingShiftedWindowCount (B : J→Finset (Fin L)) (ε : ℂ)
    {D : Set ℂ} (hD : IsCompact D) :
    Measurable (fun p : BandMatrix W L × (J→ℂ) ↦ crossoverArcWindowEquationCount
      Finset.univ p.1 (fun b ↦ -crossoverArcShiftProfile B p.2 b) ε D) := by
  let F (p : BandMatrix W L × (J→ℂ)) :=
    p.1+Matrix.diagonal (fun i : Site W L ↦ ε*crossoverArcShiftProfile B p.2 i.1)
  have hF : Continuous F := continuous_fst.add (Continuous.matrix_diagonal (continuous_pi fun i ↦
    ((continuous_crossoverArcShiftProfile B i.1).comp continuous_snd).const_mul ε))
  have he (p : BandMatrix W L × (J→ℂ)) :
      crossoverRingArcPencilPolynomial Finset.univ p.1 (fun b ↦ -crossoverArcShiftProfile B p.2 b) ε =
        crossoverRingArcPencilPolynomial Finset.univ (F p) 0 ε := by
    apply Polynomial.funext
    intro z
    rw [eval_crossoverRingArcPencilPolynomial,eval_crossoverRingArcPencilPolynomial]
    congr 1
    ext i j
    by_cases h : i=j
    · subst j
      simp [F,Matrix.sub_apply]
      ring
    · simp [F,Matrix.sub_apply,Matrix.diagonal_apply_ne _ h]
  unfold crossoverArcWindowEquationCount
  simp_rw [he]
  exact (measurable_crossoverArcWindowEquationCount (W:=W) Finset.univ 0 ε hD).comp hF.measurable

/-- Full-ring count law after the shifts sampled on the lattice cells. -/
def crossoverFullRingShiftedCountLaw (B : J→Finset (Fin L)) (ε : ℂ) (m : ℝ) (D : I→Set ℂ) :
    Measure (I→ℕ) :=
  ((matrixLaw W L).prod (Measure.pi (fun _ : J ↦ crossoverArcUniformDiskShift m))).map
    (fun p ↦ fun i ↦ crossoverArcWindowEquationCount Finset.univ p.1
      (fun b ↦ -crossoverArcShiftProfile B p.2 b) ε (D i))

theorem exists_crossoverFullRingShiftedCountTransport
    (B V : J→Finset (Fin L)) (ε : ℂ) {m : ℝ} (hm : 0<m) (D : I→Set ℂ)
    (hD : ∀ i,IsCompact (D i)) {E : ℝ≥0∞}
    (hCost : ∀ t : J→ℂ,(∀ j,‖t j‖≤m) →
      (∫⁻ X,crossoverCountTransportCost
        ((fun i ↦ crossoverArcWindowEquationCount Finset.univ X
          (fun b ↦ -crossoverArcShiftProfile B t b) ε (D i)),
          sumCountVectors (fun j i ↦ crossoverArcShiftedWindowCount (V j) 0 ε (D i) (X,t j)))
        ∂matrixLaw W L)≤E) :
    ∃ Γ : Measure ((I→ℕ)×(I→ℕ)),
      Γ.map Prod.fst=crossoverFullRingShiftedCountLaw (W:=W) B ε m D ∧
      Γ.map Prod.snd=crossoverArcShiftedCountLaw (W:=W) V (fun _ ↦ 0) ε m D ∧
      (∫⁻ z,crossoverCountTransportCost z ∂Γ)≤E := by
  let ξ := crossoverArcUniformDiskShift m
  let ν := Measure.pi (fun _ : J ↦ ξ)
  let μ := matrixLaw W L
  have : IsProbabilityMeasure ξ := isProbabilityMeasure_crossoverArcUniformDiskShift hm
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let F (p : BandMatrix W L × (J→ℂ)) (i : I) :=
    crossoverArcWindowEquationCount Finset.univ p.1 (fun b ↦ -crossoverArcShiftProfile B p.2 b) ε (D i)
  let G (p : BandMatrix W L × (J→ℂ)) (j : J) (i : I) :=
    crossoverArcShiftedWindowCount (V j) 0 ε (D i) (p.1,p.2 j)
  let T (p : BandMatrix W L × (J→ℂ)) := (F p,sumCountVectors (G p))
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_crossoverFullRingShiftedWindowCount B ε (hD i)
  have hG : Measurable G := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (measurable_crossoverArcShiftedWindowCount _ _ _ (hD i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hT : Measurable T := hF.prodMk ((Measurable.of_discrete : Measurable (sumCountVectors (I:=I) (J:=J))).comp hG)
  have hB : ∀ᵐ t ∂ν,∀ j,‖t j‖≤m := Filter.eventually_all.mpr fun j ↦
    ((Measure.quasiMeasurePreserving_eval (fun _ : J ↦ ξ) j).ae
      (ae_norm_le_crossoverArcUniformDiskShift m))
  refine ⟨(μ.prod ν).map T,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hT]
    rfl
  · rw [Measure.map_map measurable_snd hT]
    rfl
  have hCostT : Measurable (fun p ↦ crossoverCountTransportCost (T p)) :=
    measurable_crossoverCountTransportCost.comp hT
  rw [lintegral_map measurable_crossoverCountTransportCost hT,lintegral_prod_symm' _ hCostT]
  refine (lintegral_mono_ae (g:=fun _ ↦ E) ?_).trans_eq (by simp)
  filter_upwards [hB] with t ht
  exact hCost t ht

end NHBandPoisson
