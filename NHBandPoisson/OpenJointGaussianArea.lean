module

public import NHBandPoisson.OpenJointBranchArea

/-! The exact Gaussian integral in joint square-chart coordinates,
summed over the measurable inverse branches. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W ℓ n : ℕ}

theorem measurable_jointEntriesOfChartParameters (S : Fin (n+1) → Fin (n+1) → Prop) :
    Measurable (jointEntriesOfChartParameters S) := by
  apply measurable_pi_iff.mpr
  intro p
  unfold jointEntriesOfChartParameters
  split
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p.val.1
    · simp only [Fin.snoc_last]
      exact measurable_fst.comp (measurable_snd.comp measurable_snd)
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply _).comp measurable_fst
  · split
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem measurable_jointSquareBranchInverse (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (j : JointSpectralLabel n) :
    Measurable (jointSquareBranchInverse S j) := by
  let i := Fin.last n
  let Y := jointLabeledShift S j
  have hY : Measurable Y := measurable_jointLabeledShift S j
  have hL : Measurable (fun v : JointSupportedEntry S → ℂ ↦ jointPinnedAdjugateLine (Y v)ᵀ i ∘ Fin.castSucc) := by
    have hT : Continuous (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ Aᵀ) := by fun_prop
    have hV := (measurable_jointPinnedAdjugateLine i).comp (hT.measurable.comp hY)
    exact measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply e.castSucc).comp hV
  have hR : Measurable (fun v : JointSupportedEntry S → ℂ ↦ jointPinnedAdjugateLine (Y v) i ∘ Fin.castSucc) := by
    have hV := (measurable_jointPinnedAdjugateLine i).comp hY
    exact measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply e.castSucc).comp hV
  have hO : Measurable (fun (v : JointSupportedEntry S → ℂ) (q : JointOffPivotEntry S) ↦ v ⟨q.val,q.property.1⟩) :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨q.val,q.property.1⟩ : JointSupportedEntry S)
  exact (measurable_jointEntriesOfChartParameters S).comp
    (hL.prodMk (hR.prodMk ((measurable_jointLabeledEigenvalue S j).prodMk hO)))

noncomputable def jointGaussianEntriesDensity (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (x : JointSupportedEntry S → ℂ) : ℝ≥0∞ :=
  ∏ p, entryDensity W (x p)

theorem measurable_jointGaussianEntriesDensity (W : ℕ) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] : Measurable (jointGaussianEntriesDensity W S) :=
  Finset.measurable_fun_prod _ fun p _ ↦ (measurable_entryDensity W).comp (measurable_pi_apply p)

theorem jointGaussianEntryLaw_eq_withDensity (hW : 0<W) (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] :
    Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W)=
      (volume : Measure (JointSupportedEntry S → ℂ)).withDensity (jointGaussianEntriesDensity W S) := by
  simp_rw [entryLaw_eq_withDensity hW]
  exact pi_eq_withDensity_prod _ (fun _ ↦ measurable_entryDensity W)
    (fun _ ↦ by rw [← entryLaw_eq_withDensity hW]; infer_instance)

theorem lintegral_openJointGaussianBranch (hW : 0<W) (hℓ : 0<ℓ)
    (j : JointSpectralLabel (OpenJointScalarCount W ℓ))
    (F : (JointSupportedEntry (openJointScalarSupport hW hℓ) → ℂ) ×
      (JointSupportedEntry (openJointScalarSupport hW hℓ) → ℂ) → ℝ≥0∞)
    (hF : Measurable F) :
    let S := openJointScalarSupport hW hℓ
    let C := jointSquareEigenpairChart S (openJointScalarSupport_pivots hW hℓ)
    (∫⁻ x, F (openJointScalarEntries hW hℓ x,jointSquareBranchInverse S j (openJointScalarEntries hW hℓ x))
      ∂openSampleLaw W ℓ) =
      ∫⁻ u in jointSquareSpectralBranch S (openJointScalarSupport_pivots hW hℓ) j,
        ENNReal.ofReal |(fderiv ℝ C u).det| * (jointGaussianEntriesDensity W S (C u)*F (C u,u)) := by
  let S := openJointScalarSupport hW hℓ
  let hS := openJointScalarSupport_pivots hW hℓ
  let G (x : JointSupportedEntry S → ℂ) := F (x,jointSquareBranchInverse S j x)
  let R (p : (JointSupportedEntry S → ℂ) × (JointSupportedEntry S → ℂ)) :=
    jointGaussianEntriesDensity W S p.1*F p
  let ν := Measure.pi (fun _ : JointSupportedEntry S ↦ entryLaw W)
  let B := {v | JointLabeledCofactorsNonzero S j v}
  have hG : Measurable G := hF.comp (measurable_id.prodMk (measurable_jointSquareBranchInverse S j))
  have hBV : MeasurableSet B := measurableSet_jointLabeledCofactorsNonzero S j
  have hAE : ∀ᵐ v ∂ν, v∈B := ae_openJointLabeledCofactorsNonzero hW hℓ j
  change (∫⁻ x, G (openJointScalarEntries hW hℓ x) ∂openSampleLaw W ℓ)=_
  rw [(measurePreserving_openJointScalarEntries hW hℓ).lintegral_comp hG]
  change (∫⁻ x, G x ∂ν)=_
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hAE]
  rw [show ν=(volume : Measure (JointSupportedEntry S → ℂ)).withDensity (jointGaussianEntriesDensity W S)
    from jointGaussianEntryLaw_eq_withDensity hW S]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_jointGaussianEntriesDensity W S) hG hBV]
  exact lintegral_jointSquareSpectralBranch_area S hS j R

end NHBandPoisson
