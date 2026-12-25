module

public import NHBandPoisson.JointAffineAdjugateWeight
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Summing the labeled joint charts gives a single integral on the
nonzero affine domain. Multiple labels at a repeated root have zero weight. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise ENNReal

namespace NHBandPoisson

variable {n : ℕ}

theorem charpoly_eq_prod_ordered_root_factors {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) :
    A.charpoly=∏ j : Fin (Fintype.card I), (Polynomial.X-Polynomial.C (orderedEigenvalues A j)) := by
  rw [((IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic),
    ← orderedEigenvalues_multiset,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  rfl

theorem charpoly_derivative_eval_eq_zero_of_labels {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) {z : ℂ} {i j : Fin (Fintype.card I)} (hij : i≠j)
    (hi : orderedEigenvalues A i=z) (hj : orderedEigenvalues A j=z) :
    A.charpoly.derivative.eval z=0 := by
  let f (k : Fin (Fintype.card I)) : Polynomial ℂ := Polynomial.X-Polynomial.C (orderedEigenvalues A k)
  have hJ : j∈(Finset.univ.erase i : Finset (Fin (Fintype.card I))) :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hA : A.charpoly=
      ((∏ k∈(Finset.univ.erase i).erase j,f k)*f j)*f i := by
    rw [Finset.prod_erase_mul _ _ hJ,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact charpoly_eq_prod_ordered_root_factors A
  rw [hA]
  simp [Polynomial.derivative_mul,f,hi,hj]

theorem charpoly_coeff_one_sub_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (z : ℂ) :
    (A-z • 1).charpoly.coeff 1=A.charpoly.derivative.eval z := by
  have he : z • (1 : Matrix I I ℂ)=Matrix.scalar _ z := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,Matrix.smul_apply,Matrix.scalar_apply,Matrix.diagonal_apply,h]
  rw [he,Matrix.charpoly_sub_scalar]
  rw [← show (((A.charpoly.comp (Polynomial.X+Polynomial.C z)).derivative).eval 0)=
    (A.charpoly.comp (Polynomial.X+Polynomial.C z)).coeff 1 by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp]
  rw [Polynomial.derivative_comp]
  simp [Polynomial.eval_mul,Polynomial.eval_comp]

def jointSquareSpectralParameter (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) : ℂ :=
  (jointChartParametersOfEntry S hS u).2.2.1

noncomputable def jointSquareShiftedMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  jointMatrixOfEntries S (jointSquareEigenpairChart S hS u)-jointSquareSpectralParameter S hS u • 1

theorem jointSquareShiftedMatrix_eq_split (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (u : JointSupportedEntry S → ℂ) :
    jointSquareShiftedMatrix S hS u=jointSplitShiftedMatrix S hS (jointSplitChartEntryEquiv S hS u) := by
  unfold jointSquareShiftedMatrix jointSplitShiftedMatrix
  rw [jointMatrixOfEntries_chart,jointSplitChartMatrix_eq]
  have h : (jointSplitChartPack S).symm (jointSplitChartEntryEquiv S hS u)=jointChartParametersOfEntry S hS u :=
    (jointSplitChartPack S).symm_apply_apply _
  rw [h]
  simp [jointSplitSpectral,jointSquareSpectralParameter,jointSplitChartEntryEquiv,jointSplitChartPack]
  rfl

theorem jointSquareShiftedMatrix_lines (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) {u : JointSupportedEntry S → ℂ}
    (hu : u∈jointSquareChartNonzeroDomain S hS) :
    let p := jointChartParametersOfEntry S hS u
    let Y := jointSquareShiftedMatrix S hS u
    Y*ᵥjointChartLine p.2.1=0 ∧ jointChartLine p.1 ᵥ*Y=0 := by
  intro p Y
  unfold Y jointSquareShiftedMatrix
  rw [jointMatrixOfEntries_chart]
  exact jointSupportedEigenpairChart_eigenlines S (p:=p) hu

theorem jointSquareSpectralParameter_isRoot (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) {u : JointSupportedEntry S → ℂ}
    (hu : u∈jointSquareChartNonzeroDomain S hS) :
    (jointMatrixOfEntries S (jointSquareEigenpairChart S hS u)).charpoly.IsRoot
      (jointSquareSpectralParameter S hS u) := by
  let Y := jointSquareShiftedMatrix S hS u
  let r := jointChartLine (jointChartParametersOfEntry S hS u).2.1
  have hR : Y*ᵥr=0 := (jointSquareShiftedMatrix_lines S hS hu).1
  have hLast : r (Fin.last n)=1 := Fin.snoc_last _ _
  have h := congrArg (fun x ↦ Y.adjugate*ᵥx) hR
  change Y.adjugate*ᵥ(Y*ᵥr)=Y.adjugate*ᵥ0 at h
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at h
  have hD := congrFun h (Fin.last n)
  simp only [Pi.smul_apply,smul_eq_mul,hLast,mul_one,Pi.zero_apply] at hD
  change _=0
  rw [eval_charpoly_eq_det_smul_sub,← neg_sub,Matrix.det_neg]
  change _*Y.det=0
  rw [hD,mul_zero]

theorem jointSquareJacobian_zero_of_chart_failure (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) {u : JointSupportedEntry S → ℂ}
    (hu : u∈jointSquareChartNonzeroDomain S hS)
    (h : (jointSquareShiftedMatrix S hS u).charpoly.coeff 1=0 ∨
      ∃ i,(jointSquareShiftedMatrix S hS u).adjugate i i=0) :
    |(fderiv ℝ (jointSquareEigenpairChart S hS) u).det|=0 := by
  let Y := jointSquareShiftedMatrix S hS u
  rw [abs_det_fderiv_jointSquareEigenpairChart S hS hu,← jointSquareShiftedMatrix_eq_split]
  change ‖Y.charpoly.coeff 1‖^2*‖(Y.submatrix Fin.castSucc Fin.castSucc).det‖^2/_=0
  rcases h with h | ⟨i,hi⟩
  · change Y.charpoly.coeff 1=0 at h
    simp [h]
  · let p := jointChartParametersOfEntry S hS u
    let l := jointChartLine p.1
    let r := jointChartLine p.2.1
    have hp : (∀ i,l i≠0) ∧ (∀ i,r i≠0) :=
      ⟨jointChartLine_nonzero hu.1,jointChartLine_nonzero hu.2⟩
    have hv := jointSquareShiftedMatrix_lines S hS hu
    have hAdj := jointAdjugate_apply_eq_pinned_lines Y l r (Fin.last n)
      (Fin.snoc_last _ _) (Fin.snoc_last _ _) hv.2 hv.1 i i
    change Y.adjugate i i=0 at hi
    rw [hi] at hAdj
    have hD := (mul_eq_zero.mp hAdj.symm).resolve_left (mul_ne_zero (hp.2 i) (hp.1 i))
    rw [adjugate_diag_last_eq_castSuccMinor] at hD
    simp [hD]

set_option maxHeartbeats 1600000 in
theorem sum_jointSquareSpectralBranch_indicator (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j)
    (F : (JointSupportedEntry S → ℂ) → ℝ≥0∞) (u : JointSupportedEntry S → ℂ) :
    let C := jointSquareEigenpairChart S hS
    let H (x : JointSupportedEntry S → ℂ) := ENNReal.ofReal |(fderiv ℝ C x).det| * F x
    (∑ j, (jointSquareSpectralBranch S hS j).indicator H u) =
      (jointSquareChartNonzeroDomain S hS).indicator H u := by
  classical
  intro C H
  let D := jointSquareChartNonzeroDomain S hS
  let B := jointSquareSpectralBranch S hS
  let A := jointMatrixOfEntries S (C u)
  let z := jointSquareSpectralParameter S hS u
  let Y := jointSquareShiftedMatrix S hS u
  by_cases hu : u∈D
  · rw [Set.indicator_of_mem hu]
    by_cases hH : H u=0
    · rw [hH]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : u∈B j
      · rw [Set.indicator_of_mem hj,hH]
      · exact Set.indicator_of_notMem hj H
    · have hJac : |(fderiv ℝ C u).det|≠0 := by
        intro h
        apply hH
        change ENNReal.ofReal |(fderiv ℝ C u).det| * F u=0
        rw [h,ENNReal.ofReal_zero,zero_mul]
      have hRoot : A.charpoly.IsRoot z := jointSquareSpectralParameter_isRoot S hS hu
      obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues A z).mp
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hRoot)
      have hCofactors (i : Fin (n+1)) : Y.adjugate i i≠0 := by
        intro hi
        exact hJac (jointSquareJacobian_zero_of_chart_failure S hS hu (Or.inr ⟨i,hi⟩))
      have hjB : u∈B j := by
        refine ⟨hu,?_,hj.symm⟩
        change ∀ i,(jointLabeledShift S j (C u)).adjugate i i≠0
        have hY : jointLabeledShift S j (C u)=Y := by
          change A-orderedEigenvalues A j • 1=A-z • 1
          rw [hj]
        rw [hY]
        exact hCofactors
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hjB H
      · intro i _ hi
        apply Set.indicator_of_notMem
        intro hiB
        have hiZ : orderedEigenvalues A i=z := hiB.2.2.symm
        have hY : Y.charpoly.coeff 1=0 := by
          change (A-z • 1).charpoly.coeff 1=0
          rw [charpoly_coeff_one_sub_smul]
          exact charpoly_derivative_eval_eq_zero_of_labels A hi hiZ hj
        exact hJac (jointSquareJacobian_zero_of_chart_failure S hS hu (Or.inl hY))
      · simp
  · rw [Set.indicator_of_notMem hu]
    apply Finset.sum_eq_zero
    intro j _
    exact Set.indicator_of_notMem (fun h : u∈B j ↦ hu h.1) H

set_option maxHeartbeats 1600000 in
theorem lintegral_openJointGaussianUnlabelled {W L : ℕ} (hW : 0<W) (hL : 0<L)
    (F : (JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) ×
      (JointSupportedEntry (openJointScalarSupport hW hL) → ℂ) → ℝ≥0∞)
    (hF : Measurable F) :
    let S := openJointScalarSupport hW hL
    let hS := openJointScalarSupport_pivots hW hL
    let C := jointSquareEigenpairChart S hS
    (∑ j : JointSpectralLabel (OpenJointScalarCount W L), ∫⁻ x,
      F (openJointScalarEntries hW hL x,jointSquareBranchInverse S j (openJointScalarEntries hW hL x))
      ∂openSampleLaw W L) =
      ∫⁻ u in jointSquareChartNonzeroDomain S hS,
        ENNReal.ofReal |(fderiv ℝ C u).det| * (jointGaussianEntriesDensity W S (C u)*F (C u,u)) := by
  intro S hS C
  let D := jointSquareChartNonzeroDomain S hS
  let B := jointSquareSpectralBranch S hS
  let E := JointSupportedEntry S → ℂ
  let G (u : E) := jointGaussianEntriesDensity W S (C u)*F (C u,u)
  let H (u : E) := ENNReal.ofReal |(fderiv ℝ C u).det| * G u
  have hD : MeasurableSet D := (isOpen_jointSquareChartNonzeroDomain S hS).measurableSet
  have hB (j : JointSpectralLabel (OpenJointScalarCount W L)) : MeasurableSet (B j) :=
    measurableSet_jointSquareSpectralBranch S hS j
  have hCD : ContinuousOn C D := fun x hx ↦
    (differentiableAt_jointSquareEigenpairChart S hS hx).continuousAt.continuousWithinAt
  have hC (j : JointSpectralLabel (OpenJointScalarCount W L)) :
      AEMeasurable C ((volume : Measure E).restrict (B j)) :=
    (hCD.mono (fun x hx ↦ hx.1)).aemeasurable (hB j)
  have hJac : Measurable (fun u : E ↦ ENNReal.ofReal |(fderiv ℝ C u).det|) := by
    exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable).comp (measurable_fderiv ℝ C))
  have hH (j : JointSpectralLabel (OpenJointScalarCount W L)) :
      AEMeasurable H ((volume : Measure E).restrict (B j)) :=
    hJac.aemeasurable.mul (((measurable_jointGaussianEntriesDensity W S).comp_aemeasurable
      (hC j)).mul (hF.comp_aemeasurable ((hC j).prodMk aemeasurable_id)))
  have hEq (j : JointSpectralLabel (OpenJointScalarCount W L)) :
      (∫⁻ x, F (openJointScalarEntries hW hL x,
          jointSquareBranchInverse S j (openJointScalarEntries hW hL x)) ∂openSampleLaw W L)=
        ∫⁻ x, (B j).indicator H x := by
    rw [lintegral_openJointGaussianBranch hW hL j F hF,lintegral_indicator (hB j)]
  simp_rw [hEq]
  rw [← lintegral_finsetSum' _ (fun j _ ↦ (aemeasurable_indicator_iff (hB j)).mpr (hH j))]
  change (∫⁻ u, ∑ j, (B j).indicator H u)=∫⁻ u in D,H u
  calc
    _=∫⁻ u,D.indicator H u := lintegral_congr fun u ↦ sum_jointSquareSpectralBranch_indicator S hS G u
    _=_ := lintegral_indicator hD _

end NHBandPoisson
