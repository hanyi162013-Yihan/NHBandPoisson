module

public import NHBandPoisson.LengthControlledPartition
public import NHBandPoisson.PartitionRectangleRate

/-! The collar error is the expected number of eigenvalues in the
actual principal collar arcs and their split halves. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

namespace OpenPathPartition

variable {W m h : ℕ}

def collarLeftStart (P : OpenPathPartition (m+3)) (h : ℕ) (i : P.Leaf) : Fin (m+3) :=
  Fin.ofNat (m+3) ((m+3)+P.leafStart i-2*h)

def collarRightStart (P : OpenPathPartition (m+3)) (i : P.Leaf) : Fin (m+3) :=
  Fin.ofNat (m+3) (P.leafStart i)

noncomputable def collarEigenvalueCount
    (P : OpenPathPartition (m+3)) (hr : 2*h+2*h<m+3)
    (A : BandMatrix W (m+3)) (S : Set ℂ) : ℕ :=
  ∑ i : P.Leaf,
    let e := ringArcSiteEmbedding W (P.collarLeftStart h i) hr.le
    eigenvalueCountIn (A.submatrix e e) S

noncomputable def splitCollarEigenvalueCount
    (P : OpenPathPartition (m+3)) (hr : 2*h+2*h<m+3)
    (A : BandMatrix W (m+3)) (S : Set ℂ) : ℕ :=
  ∑ i : P.Leaf,
    let hs : 2*h≤m+3 := by omega
    let e₁ := ringArcSiteEmbedding W (P.collarLeftStart h i) hs
    let e₂ := ringArcSiteEmbedding W (P.collarRightStart i) hs
    eigenvalueCountIn (A.submatrix e₁ e₁) S+eigenvalueCountIn (A.submatrix e₂ e₂) S

theorem lintegral_collarEigenvalueCount_add
    (P : OpenPathPartition (m+3)) (hr : 2*h+2*h<m+3)
    {S : Set ℂ} (hS : MeasurableSet S) :
    (∫⁻ A : BandMatrix W (m+3),
      ENNReal.ofReal ((P.collarEigenvalueCount hr A S:ℝ)+(P.splitCollarEigenvalueCount hr A S:ℝ))
        ∂matrixLaw W (m+3))=
      ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCollarExpectedCount W h S := by
  let Ω := BandMatrix W (m+3)
  have hs : 2*h<m+3 := by omega
  let F {r : ℕ} (s : Fin (m+3)) (ht : r<m+3) (A : Ω) :=
    let e := ringArcSiteEmbedding W s ht.le
    ENNReal.ofReal (eigenvalueCountIn (A.submatrix e e) S:ℝ)
  have hF {r : ℕ} (s : Fin (m+3)) (ht : r<m+3) : Measurable (F s ht) :=
    (ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real hS)).comp
      (measurePreserving_ringArcRestriction W s ht).measurable
  have hInt {r : ℕ} (s : Fin (m+3)) (ht : r<m+3) :
      (∫⁻ A : Ω, F s ht A ∂matrixLaw W (m+3))=expectedOpenCount W r S :=
    (measurePreserving_ringArcRestriction W s ht).lintegral_comp
      (ENNReal.measurable_ofReal.comp (measurable_eigenvalueCountIn_real hS))
  let G (i : P.Leaf) (A : Ω) :=
    F (P.collarLeftStart h i) hr A+
      (F (P.collarLeftStart h i) hs A+F (P.collarRightStart i) hs A)
  have hG (i : P.Leaf) : Measurable (G i) :=
    (hF (P.collarLeftStart h i) hr).add
      ((hF (P.collarLeftStart h i) hs).add (hF (P.collarRightStart i) hs))
  have hEq (A : Ω) :
      ENNReal.ofReal ((P.collarEigenvalueCount hr A S:ℝ)+(P.splitCollarEigenvalueCount hr A S:ℝ))=
        ∑ i : P.Leaf, G i A := by
    rw [← Nat.cast_add,ENNReal.ofReal_natCast]
    unfold collarEigenvalueCount splitCollarEigenvalueCount
    unfold G F
    simp only [ENNReal.ofReal_natCast,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib]
  simp_rw [hEq]
  rw [lintegral_finsetSum _ (fun i _ ↦ hG i)]
  have hGi (i : P.Leaf) : (∫⁻ A : Ω, G i A ∂matrixLaw W (m+3))=cutCollarExpectedCount W h S := by
    unfold G
    rw [lintegral_add_left (hF (P.collarLeftStart h i) hr),
      lintegral_add_left (hF (P.collarLeftStart h i) hs),hInt (P.collarLeftStart h i) hr,
      hInt (P.collarLeftStart h i) hs,hInt (P.collarRightStart i) hs]
    rfl
  simp only [hGi,Finset.sum_const,Finset.card_univ,P.card_leaf,nsmul_eq_mul]

end OpenPathPartition

/-- Lemma 4.4 for a region with boundary trace control, with the
principal collar counts explicitly coupled to the original ring. -/
theorem exists_ringPartition_count_comparison_actualCollars
    {δ D R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀) :
    ∃ a>0, ∃ b>0, ∀ {W m h : ℕ} (P : OpenPathPartition (m+3)),
      P.minimumLength (2*h) → 0<W → 0<h → ∀ hr : 2*h+2*h<m+3,
      a*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤(↑(h-1):ℝ) →
      ∀ U : SpectralCountRegion, U.factor≤R₀ → U.boundary⊆bulk δ →
      (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
        |(eigenvalueCountIn A U.interior:ℝ)-(P.eigenvalueCount U.interior (cutPeriodicWrap A):ℝ)| ∂matrixLaw W (m+3))≤
        (∫⁻ A : BandMatrix W (m+3), ENNReal.ofReal
          ((P.collarEigenvalueCount hr A U.interior:ℝ)+(P.splitCollarEigenvalueCount hr A U.interior:ℝ))
          ∂matrixLaw W (m+3))+
        ENNReal.ofReal (b*(((m+3)*W:ℕ):ℝ)^(-D)) := by
  obtain ⟨a,ha,b,hb,hCompare⟩ := exists_ringPartition_count_comparison hδ hδ' hD hR₀
  refine ⟨a,ha,b,hb,?_⟩
  intro W m h P hP hW hh hr hScale U hSize hBoundary
  rw [P.lintegral_collarEigenvalueCount_add hr U.measurable_interior]
  exact hCompare P hP hW hh hr hScale U hSize hBoundary

end NHBandPoisson
