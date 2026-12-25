module

public import NHBandPoisson.BoxResolventMoments
public import NHBandPoisson.PinnedResolventKernel

/-! A projective chart at a fixed spectral parameter with one omitted row. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

/-- The retained shifted principal matrix when the diagonal increments
away from the omitted row are d. -/
def fixedKernelMinor (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (d : DeletedSite i → ℂ) : Matrix (DeletedSite i) (DeletedSite i) ℂ :=
  principalMinor O i + Matrix.diagonal (fun j ↦ d j - z)

def fixedKernelColumn (O : BandMatrix W ℓ) (i : Site W ℓ) : DeletedSite i → ℂ :=
  fun j ↦ O j.val i

/-- Solve the retained row equations by varying the corresponding
diagonal entries while keeping the pin coordinate equal to one. -/
noncomputable def fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) : DeletedSite i → ℂ :=
  fun j ↦ z - ((principalMinor O i *ᵥ x) j + fixedKernelColumn O i j) / x j

/-- Solve for the free vector coordinates at a fixed diagonal. -/
noncomputable def fixedKernelFreeVector (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (d : DeletedSite i → ℂ) : DeletedSite i → ℂ :=
  -((fixedKernelMinor O z i d)⁻¹ *ᵥ fixedKernelColumn O i)

theorem fixedKernelMinor_eq_shiftedPrincipalMinor (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (d : DeletedSite i → ℂ) :
    fixedKernelMinor O z i d = principalMinor (shiftedBandMatrix (O + Matrix.diagonal (extendAtZero i d)) z) i := by
  ext j k
  have hk : j.val = k.val ↔ j = k := Subtype.val_injective.eq_iff
  by_cases h : j = k
  · subst k
    simp [fixedKernelMinor, principalMinor, shiftedBandMatrix]
    ring
  · simp [fixedKernelMinor, principalMinor, shiftedBandMatrix, h,hk]

theorem fixedKernelFreeVector_eq_pinnedRowCandidate (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (d : DeletedSite i → ℂ) (j : DeletedSite i) :
    fixedKernelFreeVector O z i d j =
      pinnedRowCandidate (O + Matrix.diagonal (extendAtZero i d)) z i j.val := by
  let A := O + Matrix.diagonal (extendAtZero i d)
  let B := fixedKernelMinor O z i d
  have hC (k : DeletedSite i) : shiftedBandMatrix A z k.val i = fixedKernelColumn O i k := by
    simp [A, shiftedBandMatrix, fixedKernelColumn, k.property]
  change (-(B⁻¹ *ᵥ fixedKernelColumn O i)) j = _
  have hB : principalMinor (shiftedBandMatrix A z) i = B :=
    (fixedKernelMinor_eq_shiftedPrincipalMinor O z i d).symm
  simp only [pinnedRowCandidate, Pi.add_apply, Pi.single_eq_of_ne j.property, extendAtZero_at_retained, zero_add]
  change (-(B⁻¹ *ᵥ fixedKernelColumn O i)) j =
    (-((principalMinor (shiftedBandMatrix A z) i)⁻¹ *ᵥ
      (fun k : DeletedSite i ↦ shiftedBandMatrix A z k.val i))) j
  rw [hB]
  rw [show (fun k : DeletedSite i ↦ shiftedBandMatrix A z k.val i) = fixedKernelColumn O i from funext hC]

theorem fixedKernelMinor_mulVec_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0) :
    fixedKernelMinor O z i (fixedKernelDiagonal O z i x) *ᵥ x = -fixedKernelColumn O i := by
  rw [fixedKernelMinor, Matrix.add_mulVec]
  funext j
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  change (principalMinor O i *ᵥ x) j +
    ((fixedKernelDiagonal O z i x j - z) * x j) = -fixedKernelColumn O i j
  unfold fixedKernelDiagonal
  rw [show z - ((principalMinor O i *ᵥ x) j + fixedKernelColumn O i j) / x j - z =
      -(((principalMinor O i *ᵥ x) j + fixedKernelColumn O i j) / x j) by ring,
    neg_mul, div_mul_cancel₀ _ (hx j)]
  ring

theorem fixedKernelMinor_mulVec_fixedKernelFreeVector (O : BandMatrix W ℓ) (z : ℂ)
    (i : Site W ℓ) (d : DeletedSite i → ℂ) (hd : (fixedKernelMinor O z i d).det ≠ 0) :
    fixedKernelMinor O z i d *ᵥ fixedKernelFreeVector O z i d = -fixedKernelColumn O i := by
  rw [fixedKernelFreeVector, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem fixedKernelDiagonal_eq_of_solution (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    (x d : DeletedSite i → ℂ) (hx : ∀ j, x j ≠ 0)
    (he : fixedKernelMinor O z i d *ᵥ x = -fixedKernelColumn O i) :
    fixedKernelDiagonal O z i x = d := by
  funext j
  have hj := congrFun he j
  rw [fixedKernelMinor, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal] at hj
  change (principalMinor O i *ᵥ x) j + (d j - z) * x j = -fixedKernelColumn O i j at hj
  change z - ((principalMinor O i *ᵥ x) j + fixedKernelColumn O i j) / x j = d j
  field_simp [hx j]
  linear_combination -hj

def fixedKernelChartDomain (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Set (DeletedSite i → ℂ) :=
  {x | (∀ j, x j ≠ 0) ∧ (fixedKernelMinor O z i (fixedKernelDiagonal O z i x)).det ≠ 0}

def fixedKernelGoodDiagonals (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Set (DeletedSite i → ℂ) :=
  {d | (fixedKernelMinor O z i d).det ≠ 0 ∧ ∀ j, fixedKernelFreeVector O z i d j ≠ 0}

theorem fixedKernelFreeVector_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ)
    {x : DeletedSite i → ℂ} (hx : x ∈ fixedKernelChartDomain O z i) :
    fixedKernelFreeVector O z i (fixedKernelDiagonal O z i x) = x := by
  let B := fixedKernelMinor O z i (fixedKernelDiagonal O z i x)
  have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx.2)
  apply Matrix.mulVec_injective_iff_isUnit.mpr hUnit
  exact (fixedKernelMinor_mulVec_fixedKernelFreeVector O z i _ hx.2).trans
    (fixedKernelMinor_mulVec_fixedKernelDiagonal O z i x hx.1).symm

theorem image_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    fixedKernelDiagonal O z i '' fixedKernelChartDomain O z i = fixedKernelGoodDiagonals O z i := by
  ext d
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨hx.2, ?_⟩
    rw [fixedKernelFreeVector_fixedKernelDiagonal O z i hx]
    exact hx.1
  · intro hd
    let x := fixedKernelFreeVector O z i d
    have he := fixedKernelDiagonal_eq_of_solution O z i x d hd.2
      (fixedKernelMinor_mulVec_fixedKernelFreeVector O z i d hd.1)
    exact ⟨x, ⟨hd.2, he.symm ▸ hd.1⟩, he⟩

theorem injOn_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Set.InjOn (fixedKernelDiagonal O z i) (fixedKernelChartDomain O z i) := by
  intro x hx y hy he
  rw [← fixedKernelFreeVector_fixedKernelDiagonal O z i hx, he,
    fixedKernelFreeVector_fixedKernelDiagonal O z i hy]

theorem continuous_fixedKernelMinor (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Continuous (fixedKernelMinor O z i) := by
  apply continuous_matrix
  intro j k
  by_cases h : j = k
  · subst k
    simp only [fixedKernelMinor, Matrix.add_apply, Matrix.diagonal_apply_eq]
    exact continuous_const.add ((continuous_apply j).sub continuous_const)
  · simp only [fixedKernelMinor, Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]
    exact continuous_const

theorem measurable_fixedKernelDiagonal (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    Measurable (fixedKernelDiagonal O z i) := by
  apply measurable_pi_iff.mpr
  intro j
  have hN : Continuous (fun x ↦ (principalMinor O i *ᵥ x) j + fixedKernelColumn O i j) :=
    ((continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)).add continuous_const
  exact measurable_const.sub (hN.measurable.div (measurable_pi_apply j))

theorem measurableSet_fixedKernelChartDomain (O : BandMatrix W ℓ) (z : ℂ) (i : Site W ℓ) :
    MeasurableSet (fixedKernelChartDomain O z i) := by
  have hS : MeasurableSet {x : DeletedSite i → ℂ | ∀ j, x j ≠ 0} := by
    rw [show {x : DeletedSite i → ℂ | ∀ j, x j ≠ 0} =
      ⋂ j : DeletedSite i, {x : DeletedSite i → ℂ | x j ≠ 0} by ext x; simp]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton (0 : ℂ)).compl.preimage (measurable_pi_apply j)
  exact hS.inter ((measurableSet_singleton (0 : ℂ)).compl.preimage
    ((continuous_fixedKernelMinor O z i).matrix_det.measurable.comp (measurable_fixedKernelDiagonal O z i)))

end NHBandPoisson
