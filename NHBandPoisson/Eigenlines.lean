module

public import NHBandPoisson.Delocalization
public import NHBandPoisson.Eigenvalues
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! A measurable mark for each eigenline. The mark is the orthogonal rank-one
projector onto the line of a unit vector. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem totalMass_smul (c : ℂ) (v : BandVector W ℓ) :
    totalMass (c • v) = ‖c‖ ^ 2 * totalMass v := by
  simp only [totalMass, blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Finset.mul_sum]

theorem totalMass_pos {v : BandVector W ℓ} (hv : v ≠ 0) :
    0 < totalMass v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hcoord : ‖v (i.1, i.2)‖ ^ 2 ≤ blockMass v i.1 :=
    Finset.single_le_sum (f := fun a ↦ ‖v (i.1, a)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hblock : blockMass v i.1 ≤ totalMass v :=
    Finset.single_le_sum (f := blockMass v)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le (hcoord.trans hblock)

theorem exists_unit_rightEigenpair_iff_isRoot (A : BandMatrix W ℓ) (z : ℂ) :
    (∃ v, totalMass v = 1 ∧ RightEigenpair A z v) ↔ A.charpoly.IsRoot z := by
  rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · rintro ⟨v, hu, he⟩
    have hv : v ≠ 0 := by
      intro hzero
      subst v
      simp [totalMass, blockMass] at hu
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 he, hv⟩
  · intro hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    let s : ℝ := Real.sqrt (totalMass v)
    have hs : 0 < s := Real.sqrt_pos_of_pos (totalMass_pos hv.2)
    let c : ℂ := (s⁻¹ : ℝ)
    refine ⟨c • v, ?_, ?_⟩
    · rw [totalMass_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_pow,
        show s ^ 2 = totalMass v from Real.sq_sqrt (totalMass_pos hv.2).le,
        inv_mul_cancel₀ (totalMass_pos hv.2).ne']
    · change A *ᵥ (c • v) = z • (c • v)
      rw [Matrix.mulVec_smul, show A *ᵥ v = z • v from hv.apply_eq_smul, smul_comm]

/-- Orthogonal projection determined by a unit representative of a line. -/
noncomputable def lineProjector (v : BandVector W ℓ) : BandMatrix W ℓ :=
  Matrix.vecMulVec v (fun i ↦ Complex.conjCLE (v i))

theorem continuous_lineProjector :
    Continuous (lineProjector (W := W) (ℓ := ℓ)) := by
  apply continuous_id.matrix_vecMulVec
  exact continuous_pi fun i ↦ Complex.conjCLE.continuous.comp (continuous_apply i)

theorem lineProjector_apply_diag (v : BandVector W ℓ) (i : Site W ℓ) :
    (lineProjector v i i).re = ‖v i‖ ^ 2 := by
  change (v i * Complex.conjCLE (v i)).re = _
  rw [Complex.conjCLE_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem lineProjector_smul_of_unit {c : ℂ} (v : BandVector W ℓ) (hc : ‖c‖ ^ 2 = 1) :
    lineProjector (c • v) = lineProjector v := by
  have hconj : c * (starRingEnd ℂ) c = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, hc, Complex.ofReal_one]
  ext i j
  change (c * v i) * (starRingEnd ℂ) (c * v j) = v i * (starRingEnd ℂ) (v j)
  rw [map_mul]
  calc
    _ = (c * (starRingEnd ℂ) c) * (v i * (starRingEnd ℂ) (v j)) := by ring
    _ = _ := by rw [hconj, one_mul]

/-- All eigenvectors at a simple eigenvalue are scalar multiples of one another. -/
theorem rightEigenpair_eq_smul_of_separable {A : BandMatrix W ℓ} {z : ℂ}
    (hA : A.charpoly.Separable) {v w : BandVector W ℓ}
    (hv : v ≠ 0) (hev : RightEigenpair A z v) (hew : RightEigenpair A z w) :
    ∃ c : ℂ, c • v = w := by
  let E := Module.End.eigenspace A.mulVecLin z
  let v' : E := ⟨v, Module.End.mem_eigenspace_iff.2 hev⟩
  let w' : E := ⟨w, Module.End.mem_eigenspace_iff.2 hew⟩
  have hv' : v' ≠ 0 := by
    intro hzero
    exact hv (congrArg Subtype.val hzero)
  have hupper : Module.finrank ℂ E ≤ 1 := by
    have h := LinearMap.finrank_eigenspace_le A.mulVecLin z
    rw [A.charpoly_mulVecLin] at h
    exact h.trans (Polynomial.rootMultiplicity_le_one_of_separable hA z)
  have hlower : 0 < Module.finrank ℂ E :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨v', hv'⟩
  have hdim : Module.finrank ℂ E = 1 := by omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v' hv').1 hdim w'
  exact ⟨c, congrArg Subtype.val hc⟩

theorem rightEigenpair_lineProjector_unique {A : BandMatrix W ℓ} {z : ℂ}
    (hA : A.charpoly.Separable) {v w : BandVector W ℓ}
    (hv : totalMass v = 1) (hw : totalMass w = 1)
    (hev : RightEigenpair A z v) (hew : RightEigenpair A z w) :
    lineProjector v = lineProjector w := by
  have hv₀ : v ≠ 0 := by
    intro hzero
    simp [hzero, totalMass, blockMass] at hv
  obtain ⟨c, hcw⟩ := rightEigenpair_eq_smul_of_separable hA hv₀ hev hew
  have hcu : ‖c‖ ^ 2 = 1 := by simpa [← hcw, totalMass_smul, hv] using hw
  calc
    lineProjector v = lineProjector (c • v) := (lineProjector_smul_of_unit v hcu).symm
    _ = lineProjector w := by rw [hcw]

def IsRightLineMark (A : BandMatrix W ℓ) (z : ℂ) (P : BandMatrix W ℓ) : Prop :=
  ∃ v, totalMass v = 1 ∧ RightEigenpair A z v ∧ P = lineProjector v

private theorem isClosed_rightLineMark :
    IsClosed {p : BandMatrix W ℓ × (ℂ × BandMatrix W ℓ) |
      IsRightLineMark p.1 p.2.1 p.2.2} := by
  let T := BandMatrix W ℓ × (ℂ × BandMatrix W ℓ)
  let V := ↥{v : BandVector W ℓ | totalMass v = 1}
  let : CompactSpace V := isCompact_iff_compactSpace.mp isCompact_unitVectors
  let S : Set (T × V) := {p |
    RightEigenpair p.1.1 p.1.2.1 p.2.val ∧ p.1.2.2 = lineProjector p.2.val}
  have hv : Continuous (fun p : T × V ↦ p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : Continuous (fun p : T × V ↦ p.1.1) := continuous_fst.fst
  have hz : Continuous (fun p : T × V ↦ p.1.2.1) := continuous_fst.snd.fst
  have hP : Continuous (fun p : T × V ↦ p.1.2.2) := continuous_fst.snd.snd
  have hS : IsClosed S :=
    (isClosed_eq (hA.matrix_mulVec hv) (hz.smul hv)).inter
      (isClosed_eq hP (continuous_lineProjector.comp hv))
  have hproj : Prod.fst '' S = {p : T | IsRightLineMark p.1 p.2.1 p.2.2} := by
    ext p
    constructor
    · rintro ⟨⟨p', v⟩, ⟨he, hP⟩, hp⟩
      change p' = p at hp
      subst p'
      exact ⟨v.val, v.property, he, hP⟩
    · rintro ⟨v, hu, he, hP⟩
      exact ⟨(p, ⟨v, hu⟩), ⟨he, hP⟩, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace S hS

theorem exists_rightLineMark (A : BandMatrix W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) :
    ∃ P, IsRightLineMark A (orderedEigenvalues A j) P := by
  obtain ⟨v, hu, he⟩ := (exists_unit_rightEigenpair_iff_isRoot A _).2
    (orderedEigenvalues_isRoot A j)
  exact ⟨lineProjector v, v, hu, he, rfl⟩

/-- The indexed eigenline, represented by its orthogonal projector. On the
exceptional set of matrices with a multiple eigenvalue the mark is zero. -/
noncomputable def orderedRightLine (A : BandMatrix W ℓ)
    (j : Fin (Fintype.card (Site W ℓ))) : BandMatrix W ℓ := by
  classical
  exact if A.charpoly.Separable then Classical.choose (exists_rightLineMark A j) else 0

theorem orderedRightLine_spec {A : BandMatrix W ℓ} (hA : A.charpoly.Separable)
    (j : Fin (Fintype.card (Site W ℓ))) :
    IsRightLineMark A (orderedEigenvalues A j) (orderedRightLine A j) := by
  rw [orderedRightLine, ite_eq_left hA]
  exact Classical.choose_spec (exists_rightLineMark A j)

theorem measurable_orderedRightLine (j : Fin (Fintype.card (Site W ℓ))) :
    Measurable (fun A : BandMatrix W ℓ ↦ orderedRightLine A j) := by
  let M := BandMatrix W ℓ
  let : PolishSpace M := inferInstanceAs (PolishSpace (Site W ℓ → Site W ℓ → ℂ))
  let simple : Set M := {A | A.charpoly.Separable}
  let graph : Set (M × M) := {p | p.1 ∈ simple ∧
    IsRightLineMark p.1 (orderedEigenvalues p.1 j) p.2}
  have hsimple : MeasurableSet simple := measurableSet_charpoly_separable
  have hgraph : MeasurableSet graph := by
    let mark (p : M × M) : M × (ℂ × M) := (p.1, orderedEigenvalues p.1 j, p.2)
    have hm : Measurable mark := measurable_fst.prodMk
      (((measurable_orderedEigenvalues.eval (a := j)).comp measurable_fst).prodMk measurable_snd)
    exact (hsimple.preimage measurable_fst).inter
      (isClosed_rightLineMark.measurableSet.preimage hm)
  have hinj : Set.InjOn (Prod.fst : M × M → M) graph := by
    intro p hp q hq he
    change p.1 = q.1 at he
    obtain ⟨v, hv, hPv, hpv⟩ := hp.2
    obtain ⟨w, hw, hQw, hqw⟩ := hq.2
    have hw' : RightEigenpair p.1 (orderedEigenvalues p.1 j) w := he.symm ▸ hQw
    exact Prod.ext he (hpv.trans ((rightEigenpair_lineProjector_unique hp.1 hv hw hPv hw').trans hqw.symm))
  have hproj : MeasurableEmbedding (graph.domRestrict (Prod.fst : M × M → M)) :=
    continuous_fst.continuousOn.measurableEmbedding hgraph hinj
  let toGraph (A : simple) : graph :=
    ⟨(A.val, orderedRightLine A.val j), A.property, orderedRightLine_spec A.property j⟩
  have hto : Measurable toGraph :=
    hproj.measurable_comp_iff.1 measurable_subtype_coe
  apply measurable_of_restrict_of_restrict_compl hsimple
  · exact (measurable_snd.comp measurable_subtype_coe).comp hto
  · have heq : simpleᶜ.domRestrict (fun A : M ↦ orderedRightLine A j) = fun _ ↦ 0 := by
      funext A
      have hn : ¬ A.val.charpoly.Separable := A.property
      simp [Set.domRestrict, orderedRightLine, hn]
    rw [heq]
    exact measurable_const

end NHBandPoisson
