module

public import NHBandPoisson.GinibreCayleyTranslationJacobian

/-! The Cayley coordinate map is a bijection onto the unitary matrices without eigenvalue `-1`. -/

@[expose] public noncomputable section

open Matrix Set

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "I" => Fin k × Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (I → ℝ)

theorem ginibreCayley_zero (h : (0:M).IsHermitian) :
    ginibreCayley (0:M) h = 1 := by
  apply Subtype.ext
  simp [ginibreCayley,ginibreCayleyNumerator,ginibreCayleyDenominator]

theorem ginibreCayley_eq_imp_eq (H K : M) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h : ginibreCayley H hH=ginibreCayley K hK) :
    H=K := by
  have h' := ginibreCayley_difference H K hH hK
  rw [h,sub_self,Matrix.mul_zero,Matrix.zero_mul] at h'
  have h₂ : (2*Complex.I:ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact sub_eq_zero.mp ((smul_eq_zero.mp h'.symm).resolve_left h₂)

theorem isUnit_det_one_add_ginibreCayley (H : M) (hH : H.IsHermitian) :
    IsUnit (1+(ginibreCayley H hH).val).det := by
  let D := ginibreCayleyDenominator H
  have hD : (1+(ginibreCayley H hH).val)*D=(2:ℂ) • (1:M) := by
    rw [Matrix.add_mul,Matrix.one_mul,ginibreCayley_mul_denominator]
    unfold D ginibreCayleyDenominator ginibreCayleyNumerator
    module
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have h := congrArg Matrix.det hD
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_smul,Matrix.det_one,mul_one] at h
  exact (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) h.symm

def ginibreCayleyCoordinateUnitary (x : V) : U :=
  ginibreCayley (ginibreHermitianCoordinateMap k x)
    (by rw [ginibreHermitianCoordinateMap_apply]; exact isHermitian_ginibreHermitianRealCoordinates x)

theorem ginibreCayleyCoordinateUnitary_injective (k₀ : ℕ) :
    Function.Injective (@ginibreCayleyCoordinateUnitary k₀) := by
  intro x y h
  apply (ginibreHermitianCoordinateReadout_leftInverse k₀).injective
  exact ginibreCayley_eq_imp_eq _ _ _ _ h

theorem isUnit_det_one_add_ginibreCayleyCoordinateUnitary (x : V) :
    IsUnit (1+(ginibreCayleyCoordinateUnitary x).val).det :=
  isUnit_det_one_add_ginibreCayley _ _

theorem ginibreCayleyCoordinateUnitary_range (k₀ : ℕ) :
    Set.range (@ginibreCayleyCoordinateUnitary k₀) =
      {u : ComplexUnitary (Fin k₀) | IsUnit (1+u.val).det} := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact isUnit_det_one_add_ginibreCayleyCoordinateUnitary x
  · intro hu
    let H := ginibreCayleyTranslation u 0
    have hQ : IsUnit (ginibreCayleyTranslationQ u 0).det := by
      rw [ginibreCayleyTranslationQ_affine,Matrix.mul_zero,smul_zero,add_zero,add_comm u.val]
      exact hu
    have hH := ginibreCayleyTranslation_isHermitian u 0 Matrix.isHermitian_zero hQ
    refine ⟨ginibreHermitianCoordinateReadout k₀ H,?_⟩
    have he := ginibreCayley_ginibreCayleyTranslation u 0 Matrix.isHermitian_zero hQ
    rw [ginibreCayley_zero, mul_one] at he
    apply Subtype.ext
    change (ginibreCayleyNumerator (ginibreHermitianCoordinateMap k₀
      (ginibreHermitianCoordinateReadout k₀ H))) *
      (ginibreCayleyDenominator (ginibreHermitianCoordinateMap k₀
        (ginibreHermitianCoordinateReadout k₀ H)))⁻¹ = u.val
    rw [ginibreHermitianCoordinateMap_readout_of_isHermitian H hH]
    exact congrArg Subtype.val he

def ginibreCayleyTranslationDomain (u : U) : Set V :=
  {x | IsUnit (ginibreCayleyTranslationQ u (ginibreHermitianCoordinateMap k x)).det}

theorem mem_ginibreCayleyTranslationDomain_iff (u : U) (x : V) :
    x ∈ ginibreCayleyTranslationDomain u ↔ IsUnit (1+(u*ginibreCayleyCoordinateUnitary x).val).det := by
  let H := ginibreHermitianCoordinateMap k x
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  change IsUnit (ginibreCayleyTranslationQ u H).det ↔ IsUnit (1+u.val*(ginibreCayley H hH).val).det
  rw [ginibreCayleyTranslationQ_eq_add_cayley_mul_denominator u H hH,Matrix.det_mul]
  simp only [isUnit_iff_ne_zero,mul_ne_zero_iff]
  exact ⟨And.left,fun h ↦ ⟨h,hD.ne_zero⟩⟩

theorem ginibreCayleyCoordinateUnitary_translation (u : U) (x : V)
    (hx : x ∈ ginibreCayleyTranslationDomain u) :
    ginibreCayleyCoordinateUnitary (ginibreCayleyCoordinateTranslation u x) =
      u*ginibreCayleyCoordinateUnitary x := by
  let H := ginibreHermitianCoordinateMap k x
  have hH : H.IsHermitian := by
    dsimp only [H]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates x
  have hT := ginibreCayleyTranslation_isHermitian u H hH hx
  have h := ginibreCayley_ginibreCayleyTranslation u H hH hx
  apply Subtype.ext
  let T := ginibreCayleyTranslation u H
  let S := ginibreHermitianCoordinateMap k (ginibreHermitianCoordinateReadout k T)
  change ginibreCayleyNumerator S*(ginibreCayleyDenominator S)⁻¹ =
    u.val*(ginibreCayley H hH).val
  have hS : S=T := ginibreHermitianCoordinateMap_readout_of_isHermitian T hT
  rw [hS]
  exact congrArg Subtype.val h

theorem ginibreCayleyCoordinateTranslation_injOn (u : U) :
    Set.InjOn (ginibreCayleyCoordinateTranslation u) (ginibreCayleyTranslationDomain u) := by
  intro x hx y hy h
  apply ginibreCayleyCoordinateUnitary_injective k
  have h' := congrArg ginibreCayleyCoordinateUnitary h
  rw [ginibreCayleyCoordinateUnitary_translation u x hx,
    ginibreCayleyCoordinateUnitary_translation u y hy] at h'
  exact mul_left_cancel h'

theorem ginibreCayleyCoordinateTranslation_leftInverse (u : U) (x : V)
    (hx : x ∈ ginibreCayleyTranslationDomain u) :
    ginibreCayleyCoordinateTranslation u x ∈ ginibreCayleyTranslationDomain u⁻¹ ∧
      ginibreCayleyCoordinateTranslation u⁻¹ (ginibreCayleyCoordinateTranslation u x)=x := by
  let y := ginibreCayleyCoordinateTranslation u x
  have hY := ginibreCayleyCoordinateUnitary_translation u x hx
  have hi : u⁻¹*ginibreCayleyCoordinateUnitary y=ginibreCayleyCoordinateUnitary x := by
    rw [hY,← mul_assoc,inv_mul_cancel,one_mul]
  have hy : y ∈ ginibreCayleyTranslationDomain u⁻¹ := by
    rw [mem_ginibreCayleyTranslationDomain_iff,hi]
    exact isUnit_det_one_add_ginibreCayleyCoordinateUnitary x
  refine ⟨hy,ginibreCayleyCoordinateUnitary_injective k ?_⟩
  rw [ginibreCayleyCoordinateUnitary_translation _ y hy,hi]

theorem ginibreCayleyCoordinateTranslation_image_domain (u : U) :
    ginibreCayleyCoordinateTranslation u '' ginibreCayleyTranslationDomain u =
      ginibreCayleyTranslationDomain u⁻¹ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (ginibreCayleyCoordinateTranslation_leftInverse u x hx).1
  · intro hy
    refine ⟨ginibreCayleyCoordinateTranslation u⁻¹ y,?_,?_⟩
    · simpa only [inv_inv] using (ginibreCayleyCoordinateTranslation_leftInverse u⁻¹ y hy).1
    · simpa only [inv_inv] using (ginibreCayleyCoordinateTranslation_leftInverse u⁻¹ y hy).2

end NHBandPoisson
