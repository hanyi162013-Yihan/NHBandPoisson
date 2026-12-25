module

public import NHBandPoisson.GinibreQUEPolynomialFamily
public import NHBandPoisson.SimultaneousWindowEigenlineMarks

/-! The projector event gives the simultaneous bounds for every
unit eigenvector, with a measurable exceptional event of polynomial size. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem measurableSet_ginibreBulkQUEFamilyGoodProjectors {W L : ℕ} {J : Type*} [Finite J]
    (A : J→BandMatrix W L) (r s : ℝ) :
    MeasurableSet (ginibreBulkQUEFamilyGoodProjectors A r s) := by
  have h : ginibreBulkQUEFamilyGoodProjectors A r s=
      (⋂ b : Fin L,{P | |(L:ℝ)*markedBlockMass P b-1|≤r})∩(ginibreMarkedHermitianFamilyFailure A s)ᶜ := by
    ext P
    simp [ginibreBulkQUEFamilyGoodProjectors]
  rw [h]
  apply MeasurableSet.inter _ (measurableSet_ginibreMarkedHermitianFamilyFailure A s).compl
  apply MeasurableSet.iInter
  intro b
  exact measurableSet_le (continuous_abs.measurable.comp
    (((continuous_markedBlockMass b).measurable.const_mul _).sub_const _)) measurable_const

theorem ginibreBulkQUEFamilyGoodProjectors_lineProjector {W L : ℕ} {J : Type*}
    (A : J→BandMatrix W L) (v : BandVector W L) {r : ℝ} (hr : 0≤r)
    (hv : lineProjector v∈ginibreBulkQUEFamilyGoodProjectors A r r) :
    relativeBlockError v≤r ∧ ∀ j,relativeBlockError v+
      |ginibreHermitianForm (A j) (WithLp.toLp 2 v)-(A j).trace.re/((W*L:ℕ):ℝ)|≤2*r := by
  have hM : relativeBlockError v≤r := (relativeBlockError_le_iff hr).mpr fun i ↦ by
    simpa only [markedBlockMass_lineProjector] using hv.1 i
  refine ⟨hM,fun j ↦ ?_⟩
  have h : |ginibreEigenlineHermitianForm (A j) (lineProjector v)-(A j).trace.re/((W*L:ℕ):ℝ)|≤r :=
    le_of_not_gt (fun h ↦ hv.2 ⟨j,h⟩)
  rw [ginibreEigenlineHermitianForm_lineProjector] at h
  exact (add_le_add hM h).trans_eq (two_mul r).symm

set_option maxHeartbeats 9500000 in
theorem ginibreQUE_polynomial_family_all_unit_eigenvectors {w L : ℕ→ℕ} {δ C D : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C) (hD : 0<D)
    (hL : ∀ n,4≤L n) (hN : Tendsto (fun n ↦ (w n+1)*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ ((w n:ℝ)+1)^2 /
      ((((w n+1)*L n:ℕ):ℝ)*Real.log (((w n+1)*L n:ℕ):ℝ))) atTop atTop)
    (J : ℕ→Type*) [∀ n,Fintype (J n)]
    (A : ∀ n,J n→BandMatrix (w n+1) (L n))
    (hA : ∀ n j,(A n j).IsHermitian) (hOp : ∀ n j,‖A n j‖≤1)
    (hCard : ∀ n,(Fintype.card (J n):ℝ)≤(((w n+1)*L n:ℕ):ℝ)^C) :
    ∃ K>0,∃ E : ∀ n,Set (BandMatrix (w n+1) (L n)),
      (∀ n,MeasurableSet (E n)) ∧ HasPolynomialTail (fun n ↦ w n+1) L D (fun n ↦ (E n)ᶜ) ∧
      ∀ n,∀ X∈E n,∀ z∈bulk δ,∀ v : BandVector (w n+1) (L n),totalMass v=1 →
      (RightEigenpair X z v ∨ LeftEigenpair X z v) →
      let r := K*delocalizationMassAmplitude (w n+1) (L n)
      relativeBlockError v≤r ∧ ∀ j,relativeBlockError v+
        |ginibreHermitianForm (A n j) (WithLp.toLp 2 v)-(A n j).trace.re/(((w n+1)*L n:ℕ):ℝ)|≤2*r := by
  obtain ⟨K,hK,B,hB,H⟩ := ginibreQUE_polynomial_family hδ hδ' hC hD hL hN hScale J A hA hOp hCard
  let r (n : ℕ) := K*delocalizationMassAmplitude (w n+1) (L n)
  let S (n : ℕ) := ginibreBulkQUEFamilyGoodProjectors (A n) (r n) (r n)
  let E (n : ℕ) := eigenlineWindowGoodEvent (bulk δ) (S n)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_eigenlineWindowGoodEvent (measurableSet_bulk δ)
    (measurableSet_ginibreBulkQUEFamilyGoodProjectors _ _ _)
  refine ⟨K,hK,E,hE,⟨B,hB,?_⟩,?_⟩
  · filter_upwards [H] with n hn
    let μ := matrixLaw (w n+1) (L n)
    have h : μ.real (E n)ᶜ=μ.real (eigenlineWindowFailures (bulk δ) (S n)) :=
      measureReal_compl_eigenlineWindowGoodEvent μ
        (ae_charpoly_separable (ℓ:=L n) (Nat.succ_pos _)) (matrixLaw_map_adjoint _ _)
    have hEq : μ (E n)ᶜ=μ (eigenlineWindowFailures (bulk δ) (S n)) := by
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
    change μ (E n)ᶜ≤_
    rw [hEq]
    exact hn
  · intro n X hX z hz v hv hEv
    have h := lineProjector_mem_of_notMem_eigenlineWindowFailures hX.2.1 hX.2.2 hX.1
    have hLine : lineProjector v∈S n := hEv.elim (h.1 z hz v hv) (h.2 z hz v hv)
    have hr : 0≤r n := by unfold r delocalizationMassAmplitude; positivity
    exact ginibreBulkQUEFamilyGoodProjectors_lineProjector (A n) v hr hLine

end NHBandPoisson
