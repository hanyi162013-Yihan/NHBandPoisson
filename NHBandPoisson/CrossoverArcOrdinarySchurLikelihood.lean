module

public import NHBandPoisson.CrossoverArcOrdinaryPinShift
public import NHBandPoisson.CrossoverRankOneSpatialLikelihood
public import NHBandPoisson.SchurFlagAmbientRegression

/-! The physical diagonal likelihood is unchanged by the Schur
reindexing and the split into pivot and free row coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ENNReal NNReal

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem crossoverArcOrdinaryPinLikelihood_eq_diagProduct (δ : I→ℂ) (X : M) :
    crossoverArcOrdinaryPinLikelihood δ X=
      ∏ i : I,circularGaussianShiftLikelihood ((6*(W:ℝ≥0))⁻¹) (-δ i) (X i i) := by
  classical
  let p (i : I) := crossoverArcDiagonalCoordinate i
  let F (j : DirectedEntry W l) := circularGaussianShiftLikelihood ((6*(W:ℝ≥0))⁻¹)
    (-(crossoverArcDiagonalSampleOffset δ j)) (X j.val.1 j.val.2)
  have hp : Function.Injective p := by
    intro i j h
    exact congrArg (fun a : DirectedEntry W l ↦ a.val.1) h
  have hOff (j : DirectedEntry W l) (h : j∉Finset.univ.image p) : j.val.1≠j.val.2 := by
    intro hj
    exact h (Finset.mem_image.mpr ⟨j.val.1,Finset.mem_univ _,Subtype.ext (Prod.ext rfl hj)⟩)
  change (∏ j,F j)=_
  calc
    _ = ∏ j∈Finset.univ.image p,F j := (Finset.prod_subset (Finset.subset_univ _) (fun j _ hj ↦ by
      simp [F,crossoverArcDiagonalSampleOffset,hOff j hj,circularGaussianShiftLikelihood])).symm
    _ = _ := by rw [Finset.prod_image hp.injOn]; simp [F,p,crossoverArcDiagonalCoordinate,crossoverArcDiagonalSampleOffset]

set_option maxHeartbeats 2100000 in
theorem crossoverArcOrdinaryPinLikelihood_eq_schurSplit
    {k m : ℕ} (d : (Fin k⊕Fin m)≃I)
    (q : SchurFlagSupportedPivots (k:=k) (schurFlagReindexedRingSupport d))
    (δ : I→ℂ) (Z : Matrix (Fin k⊕Fin m) (Fin k⊕Fin m) ℂ) :
    let S := schurFlagReindexedRingSupport d
    let Δ := Matrix.diagonal (fun r : Fin k⊕Fin m ↦ -δ (d r))
    crossoverArcOrdinaryPinLikelihood δ (Z.submatrix d.symm d.symm)=
      schurFlagRegressionShiftLikelihood S q ((6*(W:ℝ≥0))⁻¹)
        (schurFlagSplitAmbientNoise S q Δ) (schurFlagSplitAmbientNoise S q Z) := by
  intro S Δ
  let R := Fin k⊕Fin m
  let γ := ((6*(W:ℝ≥0))⁻¹)
  rw [crossoverArcOrdinaryPinLikelihood_eq_diagProduct]
  unfold schurFlagRegressionShiftLikelihood
  have hRow (r : R) :
      (∏ j : Fin k⊕SchurFlagFreeLabel S q r,
        circularGaussianShiftLikelihood γ (schurFlagSplitAmbientNoise S q Δ r j)
          (schurFlagSplitAmbientNoise S q Z r j))=circularGaussianShiftLikelihood γ (-δ (d r)) (Z r r) := by
    let t : SchurFlagActiveLabel S r := ⟨r,Or.inl rfl⟩
    let e := schurFlagSupportedRowEquiv S q r
    let j₀ := e.symm t
    have hJ : (e j₀).val=r := by simp [j₀,t]
    rw [Finset.prod_eq_single j₀]
    · simp only [schurFlagSplitAmbientNoise]
      change circularGaussianShiftLikelihood γ (Δ r (e j₀).val) (Z r (e j₀).val)=_
      rw [hJ]
      simp [Δ]
    · intro j _ hj
      have hne : r≠(e j).val := by
        intro he
        have hEq : e j=e j₀ := Subtype.ext (he.symm.trans hJ.symm)
        exact hj (e.injective hEq)
      simp only [schurFlagSplitAmbientNoise]
      change circularGaussianShiftLikelihood γ (Δ r (e j).val) (Z r (e j).val)=1
      simp [Δ,Matrix.diagonal_apply_ne _ hne,circularGaussianShiftLikelihood]
    · simp
  rw [Finset.prod_congr rfl (fun r _ ↦ hRow r)]
  exact Fintype.prod_equiv d.symm _ _ (fun i ↦ by
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,γ])

end NHBandPoisson
