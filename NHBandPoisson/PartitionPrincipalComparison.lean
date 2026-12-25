module

public import NHBandPoisson.PartitionSplitCollarMatrix

/-! The comparison across cuts, expressed with the original sampled
matrix, its decoupled version, and their principal collar submatrices. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem ae_matrixLaw_zero_off_band (W ℓ : ℕ) :
    ∀ᵐ A ∂matrixLaw W ℓ,∀ u v,¬Adjacent u.1 v.1 → A u v=0 := by
  rw [matrixLaw,(measurableEmbedding_assemble W ℓ).ae_map_iff]
  exact ae_of_all _ fun x u v h ↦ by simp only [assemble,dite_eq_right h]

/-- Lemma 4.4 with the collar error given by the two principal submatrices
on the same union of collar sites. -/
theorem exists_ringPartition_count_comparison_principalCollars
    {δ D R₀ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀) :
    ∃ a>0, ∃ b>0, ∀ {W m h : ℕ} (P : OpenPathPartition (m+3))
      (hMin : P.minimumLength (2*h+2*h+1)),0<W → 0<h → ∀ hr : 2*h+2*h<m+3,
      a*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤(↑(h-1):ℝ) →
      ∀ U : SpectralCountRegion, U.factor≤R₀ → U.boundary⊆bulk δ →
      (∫⁻ A : BandMatrix W (m+3), let Y := P.decoupledMatrix (cutPeriodicWrap A)
        ENNReal.ofReal |(eigenvalueCountIn A U.interior:ℝ)-(eigenvalueCountIn Y U.interior:ℝ)|
          ∂matrixLaw W (m+3))≤
        (∫⁻ A : BandMatrix W (m+3), let Y := P.decoupledMatrix (cutPeriodicWrap A)
          ENNReal.ofReal ((P.collarPrincipalCount hMin hr A U.interior:ℝ)+
            (P.collarPrincipalCount hMin hr Y U.interior:ℝ)) ∂matrixLaw W (m+3))+
        ENNReal.ofReal (b*(((m+3)*W:ℕ):ℝ)^(-D)) := by
  obtain ⟨a,ha,b,hb,hCompare⟩ := exists_ringPartition_count_comparison_actualCollars hδ hδ' hD hR₀
  refine ⟨a,ha,b,hb,?_⟩
  intro W m h P hMin hW hh hr hScale U hSize hBoundary
  let Y (A : BandMatrix W (m+3)) := P.decoupledMatrix (cutPeriodicWrap A)
  let I := U.interior
  have hLeft (A : BandMatrix W (m+3)) : eigenvalueCountIn (Y A) I=P.eigenvalueCount I (cutPeriodicWrap A) :=
    P.eigenvalueCountIn_decoupledMatrix _ _
  have hRight :
      (fun A : BandMatrix W (m+3) ↦ ENNReal.ofReal ((P.collarPrincipalCount hMin hr A I:ℝ)+
          (P.collarPrincipalCount hMin hr (Y A) I:ℝ)))=ᵐ[matrixLaw W (m+3)]
        fun A ↦ ENNReal.ofReal ((P.collarEigenvalueCount hr A I:ℝ)+(P.splitCollarEigenvalueCount hr A I:ℝ)) := by
    filter_upwards [ae_matrixLaw_zero_off_band W (m+3)] with A hA
    rw [P.collarPrincipalCount_eq_sum hMin hr A hA,P.splitCollarPrincipalCount_eq_sum hMin hr hh A hA]
  change (∫⁻ A,ENNReal.ofReal |(eigenvalueCountIn A I:ℝ)-(eigenvalueCountIn (Y A) I:ℝ)|
      ∂matrixLaw W (m+3))≤_
  simp_rw [hLeft]
  have hRightInt := lintegral_congr_ae hRight
  rw [hRightInt]
  exact hCompare P (P.minimumLength_mono (by omega) hMin) hW hh hr hScale U hSize hBoundary

end NHBandPoisson
