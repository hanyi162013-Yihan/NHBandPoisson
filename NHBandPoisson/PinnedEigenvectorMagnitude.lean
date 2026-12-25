module

public import NHBandPoisson.BoxUnweightedMatrixMark
public import NHBandPoisson.Eigenlines
public import NHBandPoisson.PinnedResidueProduct

/-! Unit eigenvector coordinate magnitudes are measurable and can be
computed at any regular pin. Transpose eigenvectors give the left
eigenvector magnitudes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem totalMass_eq_sum_site (v : BandVector W ℓ) :
    totalMass v=∑ j : Site W ℓ, ‖v j‖^2 := by
  rw [Fintype.sum_prod_type]
  rfl

theorem norm_sq_le_totalMass (v : BandVector W ℓ) (x : Site W ℓ) : ‖v x‖^2≤totalMass v := by
  rw [totalMass_eq_sum_site]
  exact Finset.single_le_sum (f := fun j ↦ ‖v j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)

noncomputable def pinnedUnitMagnitude (A : BandMatrix W ℓ) (z : ℂ) (i x : Site W ℓ) : ℝ :=
  ‖pinnedRowCandidate A z i x‖/Real.sqrt (totalMass (pinnedRowCandidate A z i))

theorem measurable_pinnedUnitMagnitude (i x : Site W ℓ) :
    Measurable (fun p : BandMatrix W ℓ × ℂ ↦ pinnedUnitMagnitude p.1 p.2 i x) := by
  let v (p : BandMatrix W ℓ × ℂ) := pinnedRowCandidate p.1 p.2 i
  have hv : Measurable v := measurable_pinnedRowCandidate_joint i
  have hV : Measurable (fun p : BandMatrix W ℓ × ℂ ↦ totalMass (v p)) := by
    simp_rw [totalMass_eq_sum_site]
    exact Finset.measurable_fun_sum _ fun j _ ↦ (hv.eval (a := j)).norm.pow_const (2:ℕ)
  exact ((hv.eval (a := x)).norm).div (Real.continuous_sqrt.measurable.comp hV)

theorem pinnedUnitMagnitude_nonneg (A : BandMatrix W ℓ) (z : ℂ) (i x : Site W ℓ) :
    0≤pinnedUnitMagnitude A z i x := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem pinnedRowCandidate_totalMass_ge_one (A : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    1≤totalMass (pinnedRowCandidate A z i) := by
  simpa only [pinnedRowCandidate_at_pin,norm_one,one_pow] using
    norm_sq_le_totalMass (pinnedRowCandidate A z i) i

theorem pinnedUnitMagnitude_le_one (A : BandMatrix W ℓ) (z : ℂ) (i x : Site W ℓ) :
    pinnedUnitMagnitude A z i x≤1 := by
  have h := Real.sqrt_le_sqrt (norm_sq_le_totalMass (pinnedRowCandidate A z i) x)
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  exact div_le_one_of_le₀ h (Real.sqrt_nonneg _)

theorem pinnedUnitMagnitude_le_pinned (A : BandMatrix W ℓ) (z : ℂ) (i x : Site W ℓ) :
    pinnedUnitMagnitude A z i x≤‖pinnedRowCandidate A z i x‖ :=
  div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (pinnedRowCandidate_totalMass_ge_one A z i))

theorem pinnedUnitMagnitude_eq_of_unitEigenpair (A : BandMatrix W ℓ) (z : ℂ) (i x : Site W ℓ)
    (hi : (principalMinor (shiftedBandMatrix A z) i).det≠0)
    {v : BandVector W ℓ} (hv : totalMass v=1) (hEig : RightEigenpair A z v) :
    pinnedUnitMagnitude A z i x=‖v x‖ := by
  let r := pinnedRowCandidate A z i
  let T := totalMass r
  have hShift : shiftedBandMatrix A z *ᵥ v=0 := by
    unfold shiftedBandMatrix
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    change A *ᵥ v=z • v at hEig
    rw [hEig,sub_self]
  have hvR : v=v i • r :=
    eq_smul_pinnedRowCandidate_of_retainedEquations A z i hi v (fun j _ ↦ by rw [hShift]; rfl)
  have hMass : ‖v i‖^2*T=1 := by
    have h := congrArg totalMass hvR
    rw [totalMass_smul,hv] at h
    exact h.symm
  have h := calc
    ‖v i‖*Real.sqrt T=Real.sqrt (‖v i‖^2*T) := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    _ = 1 := by rw [hMass,Real.sqrt_one]
  have hT : 0<Real.sqrt T := Real.sqrt_pos.mpr (zero_lt_one.trans_le (pinnedRowCandidate_totalMass_ge_one A z i))
  have hCoord : ‖v x‖=‖v i‖*‖r x‖ := by
    have he := congrFun hvR x
    change v x=v i*r x at he
    rw [he,norm_mul]
  change ‖r x‖/Real.sqrt T=‖v x‖
  apply (div_eq_iff hT.ne').mpr
  rw [hCoord,show ‖v i‖*‖r x‖*Real.sqrt T=‖r x‖*(‖v i‖*Real.sqrt T) by ring,h,mul_one]

theorem pinnedUnitMagnitude_eq_of_isRoot (A : BandMatrix W ℓ) {z : ℂ}
    (hz : A.charpoly.IsRoot z) {i j x : Site W ℓ}
    (hi : (principalMinor (shiftedBandMatrix A z) i).det≠0)
    (hj : (principalMinor (shiftedBandMatrix A z) j).det≠0) :
    pinnedUnitMagnitude A z i x=pinnedUnitMagnitude A z j x := by
  obtain ⟨v,hv,hEig⟩ := (exists_unit_rightEigenpair_iff_isRoot A z).mpr hz
  rw [pinnedUnitMagnitude_eq_of_unitEigenpair A z i x hi hv hEig,
    pinnedUnitMagnitude_eq_of_unitEigenpair A z j x hj hv hEig]

def eigenvectorSideMatrix (left : Bool) (A : BandMatrix W ℓ) : BandMatrix W ℓ :=
  if left then Aᵀ else A

theorem continuous_eigenvectorSideMatrix (left : Bool) :
    Continuous (eigenvectorSideMatrix (W := W) (ℓ := ℓ) left) := by
  cases left
  · exact continuous_id
  · exact continuous_id.matrix_transpose

theorem eigenvectorSideMatrix_charpoly (left : Bool) (A : BandMatrix W ℓ) :
    (eigenvectorSideMatrix left A).charpoly=A.charpoly := by
  cases left <;> simp [eigenvectorSideMatrix,Matrix.charpoly_transpose]

theorem eigenvectorSideMatrix_principalMinor_det (left : Bool) (A : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) :
    (principalMinor (shiftedBandMatrix (eigenvectorSideMatrix left A) z) i).det=
      (principalMinor (shiftedBandMatrix A z) i).det := by
  cases left
  · rfl
  · change (principalMinor (shiftedBandMatrix Aᵀ z) i).det=_
    rw [shiftedBandMatrix_transpose]
    exact Matrix.det_transpose _

noncomputable def unitEigenvectorCoordinateMark (i x y : Site W ℓ) (u v : Bool)
    (p : ℂ × BandMatrix W ℓ) : ℝ≥0∞ :=
  ENNReal.ofReal (pinnedUnitMagnitude (eigenvectorSideMatrix u p.2) p.1 i x*
    pinnedUnitMagnitude (eigenvectorSideMatrix v p.2) p.1 i y)

theorem measurable_unitEigenvectorCoordinateMark (i x y : Site W ℓ) (u v : Bool) :
    Measurable (unitEigenvectorCoordinateMark i x y u v) := by
  have h (side : Bool) (j : Site W ℓ) :
      Measurable (fun p : ℂ × BandMatrix W ℓ ↦ pinnedUnitMagnitude (eigenvectorSideMatrix side p.2) p.1 i j) := by
    let T (p : ℂ × BandMatrix W ℓ) := (eigenvectorSideMatrix side p.2,p.1)
    have hT : Measurable T := ((continuous_eigenvectorSideMatrix side).measurable.comp measurable_snd).prodMk
      measurable_fst
    change Measurable ((fun q : BandMatrix W ℓ × ℂ ↦ pinnedUnitMagnitude q.1 q.2 i j) ∘ T)
    exact (measurable_pinnedUnitMagnitude i j).comp hT
  exact ENNReal.measurable_ofReal.comp ((h u x).mul (h v y))

end NHBandPoisson
