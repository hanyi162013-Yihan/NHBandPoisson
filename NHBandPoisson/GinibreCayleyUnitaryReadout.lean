module

public import NHBandPoisson.GinibreCayleyMeasurable

/-! The measurable inverse Cayley readout is continuous near the identity. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set Filter
open scoped Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

def ginibreUnitaryCayleyReadout (u : U) : V :=
  ginibreHermitianCoordinateReadout k (ginibreCayleyTranslation u 0)

theorem ginibreCayleyTranslationQ_zero (u : U) :
    ginibreCayleyTranslationQ u 0=u.val+1 := by
  simp only [ginibreCayleyTranslationQ_affine,Matrix.mul_zero,smul_zero,add_zero]

theorem ginibreCayleyTranslationP_zero (u : U) :
    ginibreCayleyTranslationP u 0=u.val-1 := by
  simp only [ginibreCayleyTranslationP_affine,Matrix.mul_zero,smul_zero,add_zero]

theorem ginibreUnitaryCayleyReadout_leftInverse :
    Function.LeftInverse (@ginibreUnitaryCayleyReadout k) ginibreCayleyCoordinateUnitary := by
  intro x
  let u := ginibreCayleyCoordinateUnitary x
  have hQ : IsUnit (ginibreCayleyTranslationQ u 0).det := by
    rw [ginibreCayleyTranslationQ_zero,add_comm]
    exact isUnit_det_one_add_ginibreCayleyCoordinateUnitary x
  have hT := ginibreCayleyTranslation_isHermitian u 0 Matrix.isHermitian_zero hQ
  have h := ginibreCayley_ginibreCayleyTranslation u 0 Matrix.isHermitian_zero hQ
  rw [ginibreCayley_zero,mul_one] at h
  have he : ginibreCayleyTranslation u 0=ginibreHermitianCoordinateMap k x :=
    ginibreCayley_eq_imp_eq _ _ hT _ h
  change ginibreHermitianCoordinateReadout k (ginibreCayleyTranslation u 0)=x
  rw [he,ginibreHermitianCoordinateReadout_leftInverse]

theorem ginibreUnitaryCayleyReadout_one : ginibreUnitaryCayleyReadout (1:U)=0 := by
  rw [ginibreUnitaryCayleyReadout,ginibreCayleyTranslation,ginibreCayleyTranslationP_zero]
  change ginibreHermitianCoordinateReadout k
    ((-Complex.I) • (((1:M)-1)*(ginibreCayleyTranslationQ (1:U) 0)⁻¹))=0
  rw [sub_self,Matrix.zero_mul,smul_zero,map_zero]

theorem measurable_ginibreUnitaryCayleyReadout : Measurable (@ginibreUnitaryCayleyReadout k) := by
  have hP : Continuous (fun u : U ↦ ginibreCayleyTranslationP u 0) := by
    simp_rw [ginibreCayleyTranslationP_zero]
    exact continuous_subtype_val.sub continuous_const
  have hQ : Continuous (fun u : U ↦ ginibreCayleyTranslationQ u 0) := by
    simp_rw [ginibreCayleyTranslationQ_zero]
    exact continuous_subtype_val.add continuous_const
  have h := ginibreMeasurable_matrix_mul hP.measurable (ginibreMeasurable_matrix_inv_of_continuous hQ)
  exact (ginibreHermitianCoordinateReadout k).continuous.measurable.comp
    ((measurable_const (a:=(-Complex.I))).smul h)

theorem continuousAt_ginibreUnitaryCayleyReadout_one :
    ContinuousAt (@ginibreUnitaryCayleyReadout k) (1:U) := by
  let Q (u : U) := ginibreCayleyTranslationQ u 0
  let P (u : U) := ginibreCayleyTranslationP u 0
  have hP : Continuous P := by
    unfold P
    simp_rw [ginibreCayleyTranslationP_zero]
    exact continuous_subtype_val.sub continuous_const
  have hQ : Continuous Q := by
    unfold Q
    simp_rw [ginibreCayleyTranslationQ_zero]
    exact continuous_subtype_val.add continuous_const
  have hQ₁ : (Q 1).det≠0 := by
    unfold Q
    rw [ginibreCayleyTranslationQ_zero]
    have h := isUnit_det_one_add_ginibreCayley (0:M) Matrix.isHermitian_zero
    rw [ginibreCayley_zero] at h
    exact h.ne_zero
  have hInv : ContinuousAt (fun u : U ↦ (Q u)⁻¹) (1:U) :=
    (continuousAt_matrix_inv (Q 1) (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hQ₁)).comp hQ.continuousAt
  exact (ginibreHermitianCoordinateReadout k).continuous.continuousAt.comp
    ((hP.continuousAt.mul hInv).const_smul (-Complex.I))

theorem measurableEmbedding_ginibreCayleyCoordinateUnitary :
    MeasurableEmbedding (@ginibreCayleyCoordinateUnitary k) := by
  refine ⟨ginibreCayleyCoordinateUnitary_injective k,
    measurable_ginibreCayleyCoordinateUnitary,fun s hs ↦ ?_⟩
  let C := @ginibreCayleyCoordinateUnitary k
  let R := @ginibreUnitaryCayleyReadout k
  have hRange : MeasurableSet (Set.range C) := by
    rw [ginibreCayleyCoordinateUnitary_range]
    simp only [isUnit_iff_ne_zero]
    exact (isOpen_ne_fun ((continuous_const.add continuous_subtype_val :
      Continuous (fun u : U ↦ (1:M)+u.val)).matrix_det) continuous_const).measurableSet
  have hEq : C '' s=Set.range C ∩ R ⁻¹' s := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,by
        change ginibreUnitaryCayleyReadout (ginibreCayleyCoordinateUnitary x) ∈ s
        rw [ginibreUnitaryCayleyReadout_leftInverse x]; exact hx⟩
    · rintro ⟨⟨x,rfl⟩,hx⟩
      refine ⟨x,?_ ,rfl⟩
      change ginibreUnitaryCayleyReadout (ginibreCayleyCoordinateUnitary x) ∈ s at hx
      rwa [ginibreUnitaryCayleyReadout_leftInverse x] at hx
  rw [hEq]
  exact hRange.inter (measurable_ginibreUnitaryCayleyReadout hs)

end NHBandPoisson
