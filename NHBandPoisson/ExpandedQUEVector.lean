module

public import NHBandPoisson.GinibreNearestQUE
public import NHBandPoisson.GinibreQUEVectorReadout
public import NHBandPoisson.GinibreAngularTracePhase

/-! Reading projector estimates simultaneously on the two eigenspaces.
The distance rank counts strictly closer eigenvalues, so ties are included. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Metric
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {W L : ℕ}

/-- The centered complex quadratic form from (1.4). -/
def expandedQUEForm (A : BandMatrix W L) (v : BandVector W L) : ℂ :=
  star v ⬝ᵥ (A *ᵥ v) - A.trace / ((W*L:ℕ):ℂ)

theorem norm_expandedQUEForm {A : BandMatrix W L} (hA : A.IsHermitian) (v : BandVector W L) :
    ‖expandedQUEForm A v‖ =
      |ginibreHermitianForm A (WithLp.toLp 2 v) - A.trace.re / ((W*L:ℕ):ℝ)| := by
  have hForm : ((star v ⬝ᵥ (A *ᵥ v)).re:ℂ) = star v ⬝ᵥ (A *ᵥ v) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (hA.im_star_dotProduct_mulVec_self v).symm)
  have hTrace : (A.trace.re:ℂ) = A.trace :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact (ginibreHermitian_trace_im_eq_zero A hA).symm)
  rw [ginibreHermitianForm_toLp,← Real.norm_eq_abs,← Complex.norm_real,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,hForm,hTrace]
  rfl

theorem expandedQUE_good_projector {A : BandMatrix W L} (hA : A.IsHermitian)
    {v : BandVector W L} {r : ℝ} (hv : lineProjector v ∈ ginibreQUEGoodProjectors A r) :
    relativeBlockError v + ‖expandedQUEForm A v‖ ≤ 2*r := by
  obtain ⟨h₁,h₂⟩ := hv
  unfold ginibreEigenlineBlockMassDeviation at h₁
  simp_rw [markedBlockMass_lineProjector] at h₁
  rw [ginibreEigenlineHermitianForm_lineProjector] at h₂
  rw [norm_expandedQUEForm hA,two_mul]
  exact add_le_add h₁ h₂

theorem measurable_ginibreCloserEigenvalueCount (a : ℂ)
    {z : BandMatrix W L → ℂ} (hz : Measurable z) :
    Measurable (fun X ↦ ginibreCloserEigenvalueCount a (z X) X) := by
  classical
  simp_rw [ginibreCloserEigenvalueCount,finitePointWindowCount,Finset.card_filter]
  apply Finset.measurable_fun_sum
  intro j _
  have h : MeasurableSet {X : BandMatrix W L | orderedEigenvalues X j ∈ ball a ‖z X - a‖} :=
    measurableSet_lt (((measurable_pi_apply j).comp measurable_orderedEigenvalues).dist
      measurable_const) (hz.sub_const a).norm
  exact Measurable.ite h measurable_const measurable_const

theorem measurableSet_ginibreNearestEigenlineFailures (a : ℂ) (m : ℕ)
    {S : Set (BandMatrix W L)} (hS : MeasurableSet S) :
    MeasurableSet (ginibreNearestEigenlineFailures m a S) := by
  have hF {J : Type} [Countable J] (F : J → BandMatrix W L → EigenpairMark W L)
      (hF : ∀ j, Measurable (F j)) : MeasurableSet
        {X | ∃ j, ginibreCloserEigenvalueCount a (F j X).1 X < m ∧ (F j X).2 ∉ S} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j ↦
      (measurableSet_lt (measurable_ginibreCloserEigenvalueCount a (hF j).fst) measurable_const).inter
        ((hF j).snd hS.compl)
  exact (hF indexedRightEigenpair measurable_indexedRightEigenpair).union
    (hF indexedLeftEigenpair measurable_indexedLeftEigenpair)

theorem expandedQUE_good_event (hW : 0 < W) (a : ℂ) (m : ℕ) (B : Set ℂ)
    (hB : MeasurableSet B) (A : BandMatrix W L) (hA : A.IsHermitian)
    (r s : ℝ) :
    ∃ E : Set (BandMatrix W L), MeasurableSet E ∧
      (matrixLaw W L).real Eᶜ ≤
        (matrixLaw W L).real (eigenlineWindowFailures B (ginibreQUEGoodProjectors A r)) +
        (matrixLaw W L).real (ginibreNearestEigenlineFailures m a (ginibreQUEGoodProjectors A s)) ∧
      ∀ X ∈ E, ∀ z : ℂ, z ∈ B ∨ ginibreCloserEigenvalueCount a z X < m →
      ∀ v : BandVector W L, totalMass v = 1 →
        RightEigenpair X z v ∨ LeftEigenpair X z v →
        relativeBlockError v + ‖expandedQUEForm A v‖ ≤ 2 * max r s := by
  let μ := matrixLaw W L
  let S := ginibreQUEGoodProjectors A
  have hm (t : ℝ) : MeasurableSet (S t) :=
    (measurableSet_le measurable_ginibreEigenlineBlockMassDeviation measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((continuous_ginibreEigenlineHermitianForm A).measurable.sub_const _)) measurable_const)
  let G := eigenlineWindowGoodEvent B (S r)
  let F := ginibreNearestEigenlineFailures m a (S s)
  refine ⟨G ∩ Fᶜ,(measurableSet_eigenlineWindowGoodEvent hB (hm r)).inter
    (measurableSet_ginibreNearestEigenlineFailures a m (hm s)).compl,?_,?_⟩
  · rw [compl_inter,compl_compl]
    refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
    exact (measureReal_compl_eigenlineWindowGoodEvent μ
      (ae_charpoly_separable hW) (matrixLaw_map_adjoint _ _)).le
  · intro X hX z hz v hv he
    have hRead (U : Set ℂ) (t : ℝ) (hu : z ∈ U)
        (hg : X ∉ eigenlineWindowFailures U (S t)) :
        relativeBlockError v + ‖expandedQUEForm A v‖ ≤ 2*t := by
      have h := lineProjector_mem_of_notMem_eigenlineWindowFailures hX.1.2.1 hX.1.2.2 hg
      exact expandedQUE_good_projector hA (he.elim (h.1 z hu v hv) (h.2 z hu v hv))
    rcases hz with hz | hz
    · exact (hRead B r hz hX.1.1).trans (by gcongr; exact le_max_left _ _)
    · let U := {w : ℂ | ginibreCloserEigenvalueCount a w X < m}
      have hg : X ∉ eigenlineWindowFailures U (S s) := hX.2
      exact (hRead U s hz hg).trans (by gcongr; exact le_max_right _ _)

end NHBandPoisson
