module

public import NHBandPoisson.CrossoverPhysicalAmbientResponse
public import NHBandPoisson.CrossoverPhysicalIncomingResponse
public import NHBandPoisson.CrossoverFlatResponseLimits

/-! Exact reindexing places the ambient and incoming zero-mode errors
in the spatial site-edge coordinates of the flat response bounds. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Topology

namespace NHBandPoisson

variable {l k : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "P" => F×F
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "H" => Matrix P P ℂ
local notation "D" => Matrix I I ℂ
local notation "S" => (I⊕I)
local notation "N" => P⊕P
local notation "A" => Matrix S S ℂ
local notation "U" => ComplexUnitary F
local notation "layout" => ginibreRingAugmentedTensorEquiv l (k+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "HS" => ginibreComplexFrobeniusSq

def crossoverPhysicalOrderedKernel (U₀ V₀ : J→J→H) : A :=
  Matrix.fromBlocks (0:D)
    (Matrix.of fun (i j : I) ↦ if j.1 < i.1 then U₀ i.1 j.1 i.2 j.2 else 0)
    (Matrix.of fun (i j : I) ↦ if i.1 < j.1 then V₀ i.1 j.1 i.2 j.2 else 0) 0

theorem crossoverFlatOrderedKernel_eq_reindex (U₀ V₀ : J→J→H) :
    (crossoverPhysicalOrderedKernel U₀ V₀).submatrix layout layout=crossoverFlatOrderedKernel U₀ V₀ := by
  ext ⟨i,p⟩ ⟨j,q⟩
  rcases i with i|i <;> rcases j with j|j <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem crossoverPhysicalZeroMode_mul_reindex (r : ℂ) (U₀ V₀ : J→J→H) :
    (crossoverPhysicalZeroMode r*crossoverPhysicalOrderedKernel U₀ V₀).submatrix layout layout=
      crossoverFlatOrderedKernel (fun i j ↦ r⁻¹ • U₀ i j) (fun i j ↦ (3/2:ℂ) • V₀ i j) := by
  rw [← crossoverFlatOrderedKernel_eq_reindex]
  congr 1
  unfold crossoverPhysicalOrderedKernel crossoverPhysicalZeroMode
  simp only [Matrix.fromBlocks_multiply,Matrix.one_mul,Matrix.smul_mul,Matrix.zero_mul,Matrix.mul_zero,
    smul_zero,add_zero,zero_add]
  congr 2
  · ext i j
    by_cases h : j.1 < i.1
    · simp only [Matrix.of_apply,h,ite_true,Matrix.smul_apply]
    · simp only [Matrix.of_apply,h,ite_false,Matrix.smul_apply,smul_zero]
  · ext i j
    by_cases h : i.1 < j.1
    · simp only [Matrix.of_apply,h,ite_true,Matrix.smul_apply]
    · simp only [Matrix.of_apply,h,ite_false,Matrix.smul_apply,smul_zero]

set_option maxHeartbeats 2800000 in
theorem ginibreComplexFrobeniusSq_crossoverPhysicalFlatOrderedResponse
    (a : ℂ) (U₀ V₀ : J→J→H) :
    let C := crossoverPhysicalOrderedKernel U₀ V₀
    let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let R := ((1-‖a‖^2:ℝ):ℂ)
    let Z := crossoverFlatOrderedKernel U₀ V₀
    let W := crossoverFlatOrderedKernel (fun i j ↦ R⁻¹ • U₀ i j) (fun i j ↦ (3/2:ℂ) • V₀ i j)
    HS (A₀⁻¹*C-crossoverPhysicalZeroMode R*C)=
      HS (((ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:H))*Z-W) := by
  intro C A₀ R Z W
  have h₀ : A₀⁻¹.submatrix layout layout = (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:H) := by
    rw [← Matrix.inv_submatrix_equiv,show A₀.submatrix layout layout=
      ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:H) from ginibreRingGaugedAugmented_flat a (1:U),
      Matrix.inv_kronecker,inv_one]
  let e := ginibreRingAugmentedTensorEquiv l (k+1)
  rw [← ginibreComplexFrobeniusSq_submatrix_equiv _ e]
  change HS ((A₀⁻¹*C).submatrix e e-(crossoverPhysicalZeroMode R*C).submatrix e e)=_
  have hC : C.submatrix e e=Z := crossoverFlatOrderedKernel_eq_reindex U₀ V₀
  have hW : (crossoverPhysicalZeroMode R*C).submatrix e e=W :=
    crossoverPhysicalZeroMode_mul_reindex R U₀ V₀
  rw [← Matrix.submatrix_mul_equiv A₀⁻¹ C e e e,h₀,hC,hW]

theorem crossoverRectangularFrobeniusSq_submatrix_equiv
    {Row Col Row' Col' : Type*} [Fintype Row] [Fintype Col] [Fintype Row'] [Fintype Col']
    (B : Matrix Row Col ℂ) (e : Row'≃Row) (f : Col'≃Col) :
    crossoverRectangularFrobeniusSq (B.submatrix e f)=crossoverRectangularFrobeniusSq B := by
  unfold crossoverRectangularFrobeniusSq
  rw [← Equiv.sum_comp f (fun j : Col ↦ ∑ i : Row, ‖B i j‖^2)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Equiv.sum_comp e (fun i : Row ↦ ‖B i (f j)‖^2)

theorem crossoverPhysicalNormal_reindex (x : X) (y : J→U) :
    let heights := ginibreFramePhysicalPrefix x
    let C := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x
    C.submatrix layout id=ginibreRingFrameNormalScale l •
      crossoverFlatPairedNormal (fun i ↦ crossoverPhysicalCausalTopFrame (heights i))
        (fun i ↦ crossoverPhysicalCausalBottomFrame (heights i) (y i)) := by
  intro heights C
  unfold C
  rw [crossoverPhysicalBalancedNormal_leftGauge]
  ext ⟨i,p⟩ (j|j)
  rcases i with i|i <;> rfl
  rcases i with i|i <;> rfl

theorem crossoverPhysicalZeroMode_normal_reindex (x : X) (y : J→U) (r : ℂ) :
    let heights := ginibreFramePhysicalPrefix x
    let C := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x
    (crossoverPhysicalZeroMode r*C).submatrix layout id=ginibreRingFrameNormalScale l •
      crossoverFlatPairedNormal (fun i ↦ r⁻¹ • crossoverPhysicalCausalTopFrame (heights i))
        (fun i ↦ (3/2:ℂ) • crossoverPhysicalCausalBottomFrame (heights i) (y i)) := by
  intro heights C
  unfold C
  rw [crossoverPhysicalBalancedNormal_leftGauge]
  simp only [crossoverPhysicalZeroMode,Matrix.fromBlocks_smul,smul_zero,Matrix.fromBlocks_multiply,
    Matrix.smul_mul,Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,zero_add,add_zero]
  ext ⟨i,p⟩ (j|j)
  · rcases i with i|i
    · simp only [Matrix.submatrix_apply,Function.id_def,show layout ((Sum.inl i),p)=Sum.inl (i,p) from rfl,
        Matrix.fromBlocks_apply₁₁,Matrix.smul_apply,smul_eq_mul,crossoverBlockCausalOuterLeft,
        crossoverFlatPairedNormal]
      ring
    · simp [Matrix.submatrix_apply,show layout ((Sum.inr i),p)=Sum.inr (i,p) from rfl,
        crossoverFlatPairedNormal]
  · rcases i with i|i
    · simp [Matrix.submatrix_apply,show layout ((Sum.inl i),p)=Sum.inl (i,p) from rfl,
        crossoverFlatPairedNormal]
    · simp only [Matrix.submatrix_apply,Function.id_def,show layout ((Sum.inr i),p)=Sum.inr (i,p) from rfl,
        Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,smul_eq_mul,crossoverBlockCausalOuterLeft,
        crossoverFlatPairedNormal]
      ring

set_option maxHeartbeats 2800000 in
theorem crossoverRectangularFrobeniusSq_crossoverPhysicalFlatNormalResponse (a : ℂ) (x : X) (y : J→U) :
    let heights := ginibreFramePhysicalPrefix x
    let C := (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary y)).val*crossoverPhysicalRawNormals x
    let A₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let R := ((1-‖a‖^2:ℝ):ℂ)
    let V := crossoverFlatPairedNormal (fun i ↦ crossoverPhysicalCausalTopFrame (heights i))
        (fun i ↦ crossoverPhysicalCausalBottomFrame (heights i) (y i))
    let W := crossoverFlatPairedNormal (fun i ↦ R⁻¹ • crossoverPhysicalCausalTopFrame (heights i))
        (fun i ↦ (3/2:ℂ) • crossoverPhysicalCausalBottomFrame (heights i) (y i))
    crossoverRectangularFrobeniusSq (A₀⁻¹*C-crossoverPhysicalZeroMode R*C)=
      crossoverRectangularFrobeniusSq
        (ginibreRingFrameNormalScale l • (((ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:H))*V-W)) := by
  intro H₀ C A₀ R V W
  have h₀ : A₀⁻¹.submatrix layout layout = (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:H) := by
    rw [← Matrix.inv_submatrix_equiv,show A₀.submatrix layout layout=
      ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:H) from ginibreRingGaugedAugmented_flat a (1:U),
      Matrix.inv_kronecker,inv_one]
  let e := ginibreRingAugmentedTensorEquiv l (k+1)
  rw [← crossoverRectangularFrobeniusSq_submatrix_equiv _ e (Equiv.refl N)]
  change crossoverRectangularFrobeniusSq ((A₀⁻¹*C).submatrix e id-(crossoverPhysicalZeroMode R*C).submatrix e id)=_
  have hC : C.submatrix e id=ginibreRingFrameNormalScale l • V := crossoverPhysicalNormal_reindex x y
  have hW : (crossoverPhysicalZeroMode R*C).submatrix e id=ginibreRingFrameNormalScale l • W :=
    crossoverPhysicalZeroMode_normal_reindex x y R
  rw [← Matrix.submatrix_mul_equiv A₀⁻¹ C e e id,h₀,hC,hW,Matrix.mul_smul,← smul_sub]

end NHBandPoisson
