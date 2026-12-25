module

public import NHBandPoisson.CrossoverArcRestrictionRootMomentMeasurable
public import NHBandPoisson.PinDiagonalDeterminant

/-! The three velocities of the interpolating determinant are
diagonal cofactor sums. A maximal cofactor provides a regular Gaussian
coordinate at every simple root. -/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}
local notation "I" => Site W l
local notation "M" => BandMatrix W l

theorem det_crossoverArc_add_singleDiagonal (Y : M) (i : I) (t : ℂ) :
    (Y+Matrix.diagonal (Pi.single i t)).det=Y.det+t*(principalMinor Y i).det := by
  have he : Y+Matrix.diagonal (Pi.single i t)=Y.updateCol i (Y.col i+Pi.single i t) := by
    ext j k
    by_cases hk : k=i
    · subst k
      by_cases hj : j=i
      · subst j
        simp [Matrix.col_apply]
      · simp [Matrix.col_apply,Matrix.diagonal_apply_ne _ hj,Pi.single_eq_of_ne hj]
    · by_cases hjk : j=k
      · subst j
        simp [hk]
      · simp [hk,Matrix.diagonal_apply_ne _ hjk]
  rw [he,Matrix.det_updateCol_add,show Y.updateCol i (Y.col i)=Y from Matrix.updateCol_eq_self Y i,
    det_updateCol_pin_basis]

theorem hasDerivAt_crossoverArc_det_diagonalCurve (Y : M) (d : I→ℂ) (c : ℂ) :
    HasDerivAt (fun t : ℂ ↦ (Y+(t-c) • Matrix.diagonal d).det)
      (∑ i, d i*(principalMinor Y i).det) c := by
  let F (A : M) := A.det
  have hF : AnalyticAt ℂ F Y := by
    have h : AnalyticAt ℂ
        (fun A : M ↦ (crossoverArcRestrictionPencilPolynomial ∅ ∅ A (fun _ ↦ 0)
          (fun _ ↦ 0) 0 0 0).eval 0) Y := by
      let e (A : M) : ℂ × (M × (ℂ × ℂ)) := (0,(A,(0,0)))
      have he : AnalyticAt ℂ e Y := analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact (analyticAt_eval_crossoverArcRestrictionPencil_joint ∅ ∅ (Finset.Subset.refl _)
        (fun _ ↦ 0) (fun _ ↦ 0) 0 (e Y)).comp he
    simpa [F,eval_crossoverArcRestrictionPencilPolynomial ∅ ∅ (Finset.Subset.refl _),
      crossoverArcRestrictionMatrix] using h
  let L := fderiv ℂ F Y
  have hD (b : M) : HasDerivAt (fun t : ℂ ↦ F (Y+(t-c) • b)) (L b) c := by
    let g (t : ℂ) := Y+(t-c) • b
    have hg : HasDerivAt g b c := by
      have hh := (((hasDerivAt_id c).sub_const c).smul_const b).const_add Y
      change HasDerivAt g ((1:ℂ) • b) c at hh
      rwa [one_smul] at hh
    have hY : g c=Y := by simp [g]
    have hL : HasFDerivAt F L (g c) := hY ▸ hF.differentiableAt.hasFDerivAt
    exact hL.comp_hasDerivAt c hg
  have hBasis (i : I) :
      L (Matrix.diagonal (Pi.single i (1:ℂ)))=(principalMinor Y i).det := by
    have h := hD (Matrix.diagonal (Pi.single i (1:ℂ)))
    have hLin : HasDerivAt (fun t : ℂ ↦ Y.det+(t-c)*(principalMinor Y i).det)
        (principalMinor Y i).det c := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id c).sub_const c).mul_const
        (principalMinor Y i).det).const_add Y.det
    apply h.unique
    apply hLin.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t ↦ by
      have he : (t-c) • Matrix.diagonal (Pi.single i (1:ℂ))=Matrix.diagonal (Pi.single i (t-c)) := by
        ext j k
        by_cases hk : j=k
        · subst k
          by_cases hj : j=i <;> simp [Matrix.smul_apply,hj,Pi.single_eq_of_ne]
        · simp [Matrix.smul_apply,Matrix.diagonal_apply_ne _ hk]
      change (Y+(t-c) • Matrix.diagonal (Pi.single i (1:ℂ))).det=_
      rw [he,det_crossoverArc_add_singleDiagonal])
  have hDiag : Matrix.diagonal d=∑ i, d i • Matrix.diagonal (Pi.single i (1:ℂ)) := by
    ext j k
    classical
    by_cases h : j=k
    · subst k
      simp [Matrix.sum_apply,Matrix.smul_apply,Pi.single_apply]
    · simp [Matrix.sum_apply,Matrix.diagonal_apply_ne _ h,Matrix.smul_apply]
  have h := hD (Matrix.diagonal d)
  have hL : L (Matrix.diagonal d)=∑ i, d i*(principalMinor Y i).det := by
    rw [hDiag,map_sum]
    simp only [map_smul,hBasis,smul_eq_mul]
  simpa only [F,hL] using h

theorem crossoverArcRestrictionPencil_diagonalCofactors
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ u : ℂ) :
    let Y := crossoverArcRestrictionMatrix U V A H η ε s σ u
    let a (i : I) := (principalMinor Y i).det
    ((crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).derivative.eval u=
      ∑ i,(-ε*crossoverArcRestrictionWeight U V s i)*a i) ∧
    (deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε s t).eval u) σ=
      ∑ i,(ε*η i)*a i) ∧
    (deriv (fun t ↦ (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u) s=
      ∑ i,(ε*(H i-u)*crossoverArcRestrictionWeightSlope U V i)*a i) := by
  intro Y a
  have he (rr tt uu : ℂ) :
      crossoverArcRestrictionMatrix U V A H η ε rr tt uu=
        Y+Matrix.diagonal (fun i ↦ (uu-u)*(-ε*crossoverArcRestrictionWeight U V s i)+
          (tt-σ)*(ε*η i)+(rr-s)*(ε*(H i-uu)*crossoverArcRestrictionWeightSlope U V i)) := by
    ext i j
    simp only [Y,crossoverArcRestrictionMatrix,Matrix.add_apply]
    by_cases hij : i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      have hG : crossoverArcRestrictionWeight U V rr i=
          crossoverArcRestrictionWeight U V s i+(rr-s)*crossoverArcRestrictionWeightSlope U V i := by
        simpa only [add_sub_cancel] using crossoverArcRestrictionWeight_add U V s (rr-s) i
      rw [hG]
      ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hC (t : ℂ) (d : I→ℂ) : Matrix.diagonal (fun i ↦ t*d i)=t • Matrix.diagonal d := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.smul_apply,hij]
  have hU (t : ℂ) : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).eval t=
      (Y+(t-u) • Matrix.diagonal (fun i ↦ -ε*crossoverArcRestrictionWeight U V s i)).det := by
    rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,he s σ t]
    simp only [sub_self,zero_mul,add_zero,hC]
  have hσ (t : ℂ) : (crossoverArcRestrictionPencilPolynomial U V A H η ε s t).eval u=
      (Y+(t-σ) • Matrix.diagonal (fun i ↦ ε*η i)).det := by
    rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,he s t u]
    simp only [sub_self,zero_mul,add_zero,zero_add,hC]
  have hs (t : ℂ) : (crossoverArcRestrictionPencilPolynomial U V A H η ε t σ).eval u=
      (Y+(t-s) • Matrix.diagonal (fun i ↦ ε*(H i-u)*crossoverArcRestrictionWeightSlope U V i)).det := by
    rw [eval_crossoverArcRestrictionPencilPolynomial U V hVU,he t σ u]
    simp only [sub_self,zero_mul,add_zero,zero_add,hC]
  exact ⟨((crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).hasDerivAt u).unique
      ((hasDerivAt_crossoverArc_det_diagonalCurve Y _ u).congr_of_eventuallyEq (Filter.Eventually.of_forall hU)),
    ((hasDerivAt_crossoverArc_det_diagonalCurve Y _ σ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hσ)).deriv,
    ((hasDerivAt_crossoverArc_det_diagonalCurve Y _ s).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hs)).deriv⟩

end NHBandPoisson
