module

public import NHBandPoisson.GinibreFamilyEigenlineIntensityTail
public import NHBandPoisson.WindowEigenlineFailureProbability

/-! Counting the possible failures transfers the finite-family bound
to all original right and left eigenlines in the bulk. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

def ginibreBulkQUEFamilyGoodProjectors {W L : ℕ} {J : Type*}
    (A : J→BandMatrix W L) (ε t : ℝ) : Set (BandMatrix W L) :=
  {P | (∀ b,|(L:ℝ)*markedBlockMass P b-1|≤ε) ∧
    P∉ginibreMarkedHermitianFamilyFailure A t}

set_option maxHeartbeats 5400000 in
theorem measure_ginibreBulkFamilyFailures_le {J : Type*} [Fintype J]
    (L k : ℕ) (hL : 4≤L)
    (A : J→BandMatrix (k+1) L) (hA : ∀ j,(A j).IsHermitian) (hC : ∀ j,‖A j‖≤1)
    (δ : ℝ) {ε t z : ℝ} (hε : 0≤ε) (ht : 0≤t) (hz : 0≤z) (hSmall : ε+t≤1) :
    let W := k+1
    let N := (W:ℝ)*L
    let μ := rightEigenpairIntensity W L
    let S := ginibreBulkQUEFamilyGoodProjectors A ε (z+3*(ε+t))
    let M := μ (Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε W L)
    let G := (L:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(W:ℝ)*min (t^2) t/8)))+
      (Fintype.card J:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-N*min (z^2) z/8)))
    matrixLaw W L (eigenlineWindowFailures (bulk δ) S)≤2*((W*L:ℕ):ℝ≥0∞)*(2*M+G) := by
  intro W N μ S M G
  let E := bulk δ×ˢSᶜ
  let F := Prod.fst ⁻¹' bulk δ ∩ markedBlockFlatnessFailure ε W L
  let Q := bulk δ×ˢginibreMarkedHermitianFamilyFailure A (z+3*(ε+t))
  let n := ((W*L:ℕ):ℝ≥0∞)
  have hW : 0<W := Nat.succ_pos _
  have hN : n≠0 := by unfold n; exact_mod_cast (Nat.mul_pos hW (by omega : 0<L)).ne'
  have hB : MeasurableSet (bulk δ) := measurableSet_bulk δ
  have hF : MeasurableSet F := (measurable_fst hB).inter (measurableSet_markedBlockFlatnessFailure ε)
  have hQ : MeasurableSet Q := hB.prod (measurableSet_ginibreMarkedHermitianFamilyFailure _ _)
  have hE : E=F∪Q := by
    classical
    ext p
    change (p.1∈bulk δ ∧ ¬ ((∀ b,|(L:ℝ)*markedBlockMass p.2 b-1|≤ε) ∧
      p.2∉ginibreMarkedHermitianFamilyFailure A (z+3*(ε+t)))) ↔
      (p.1∈bulk δ ∧ ∃ b,ε< |(L:ℝ)*markedBlockMass p.2 b-1|) ∨
        (p.1∈bulk δ ∧ p.2∈ginibreMarkedHermitianFamilyFailure A (z+3*(ε+t)))
    simp only [not_and_or,not_forall,not_le,not_not,and_or_left]
  have hE' : MeasurableSet E := hE ▸ hF.union hQ
  have hμQ : μ Q≤M+G := measure_ginibreRightIntensityHermitianFamilyFailure_le
    L k hL A hA hC (bulk δ) hB hε ht hz hSmall
  have hμ : μ E≤2*M+G := by
    rw [hE,two_mul,add_assoc]
    exact (measure_union_le _ _).trans (add_le_add le_rfl hμQ)
  have hCount : n • μ=rightEigenpairCountingMeasure W L := by
    unfold μ rightEigenpairIntensity
    rw [smul_smul,ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _),one_smul]
  have hR : rightEigenpairCountingMeasure W L E≤n*(2*M+G) := by
    rw [← hCount,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul' le_rfl hμ
  have hConj : conjugateSpectralMark ⁻¹' E=E := by
    ext p
    change (Complex.conjCLE p.1∈bulk δ ∧ p.2∉S) ↔ (p.1∈bulk δ ∧ p.2∉S)
    have h : Complex.conjCLE p.1∈bulk δ ↔ p.1∈bulk δ := by
      change ‖Complex.conjCLE p.1‖^2≤1-δ ↔ ‖p.1‖^2≤1-δ
      simp only [Complex.conjCLE_apply,Complex.norm_conj]
    rw [h]
  have hLeft : leftEigenpairCountingMeasure W L E≤n*(2*M+G) := by
    rw [leftEigenpairCountingMeasure_eq_map,Measure.map_apply measurable_conjugateSpectralMark hE',hConj]
    exact hR
  have h₁ := (measure_exists_indexedEigenpair_le_count (matrixLaw W L) _ measurable_indexedRightEigenpair hE').trans hR
  have h₂ := (measure_exists_indexedEigenpair_le_count (matrixLaw W L) _ measurable_indexedLeftEigenpair hE').trans hLeft
  refine (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← two_mul,← mul_assoc]

end NHBandPoisson
