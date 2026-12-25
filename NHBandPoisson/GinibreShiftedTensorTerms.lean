module

public import NHBandPoisson.GinibreShiftedTensorLinear
public import NHBandPoisson.GinibreRingShiftedFactors

/-! A fixed-offset tensor term carries its value, flat value and derivative
through the same site-edge embedding. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l : ℕ} {F H : Type*} [Fintype F] [DecidableEq F] [Fintype H] [DecidableEq H]
local notation "J" => Fin (l+1)
local notation "I" => (J⊕J) × (F×H)
local notation "M" => Matrix F F ℂ
local notation "N" => Matrix H H ℂ
local notation "P" => Matrix (F×H) (F×H) ℂ
local notation "Q" => Matrix I I ℂ

/-- The two local factors of a site-edge tensor contribution, with
site-independent flat values used by the reference inverse. -/
structure GinibreShiftedTensorTerm (l : ℕ) (F H : Type*) where
  rowSite : Bool
  colSite : Bool
  offset : Fin (l+1)
  scalar : ℂ
  left : Fin (l+1) → Matrix F F ℂ
  right : Fin (l+1) → Matrix H H ℂ
  flatLeft : Matrix F F ℂ
  flatRight : Matrix H H ℂ
  linearLeft : Fin (l+1) → Matrix F F ℂ
  linearRight : Fin (l+1) → Matrix H H ℂ

namespace GinibreShiftedTensorTerm

variable (t : GinibreShiftedTensorTerm l F H)

def tensor (i : J) : P := t.scalar • (t.left i ⊗ₖ t.right i)

def flatTensor : P := t.scalar • (t.flatLeft ⊗ₖ t.flatRight)

def linearTensor (i : J) : P :=
  t.scalar • (t.linearLeft i ⊗ₖ t.flatRight+t.flatLeft ⊗ₖ t.linearRight i)

def embed (A : J → P) : Q :=
  ginibreShiftedBlockPerturbation t.rowSite t.colSite t.offset A

def actual : Q := t.embed t.tensor

def flat : Q := t.embed (fun _ ↦ t.flatTensor)

def linear : Q := t.embed t.linearTensor

theorem trace_mul_flatInverse_linear (a : ℂ)
    (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) :
    let G := ginibreFlatAugmentedSiteEdge (l+1) a
    let C := G ⊗ₖ (1:P)
    (C⁻¹*t.linear).trace=G⁻¹ (ginibreSiteEdgeLabel t.colSite t.offset)
      (ginibreSiteEdgeLabel t.rowSite 0)*t.scalar*
      ((∑ i, (t.linearLeft i).trace)*t.flatRight.trace+
        t.flatLeft.trace*(∑ i, (t.linearRight i).trace)) :=
  trace_ginibreFlatShiftedBlock_tensor_linear a t.scalar hA t.rowSite t.colSite t.offset
    t.flatLeft t.flatRight t.linearLeft t.linearRight

theorem norm_entry_deviation_and_remainder {C D : ℝ} (r : J → ℝ)
    (hr : ∀ i, 0≤r i) (hr₁ : ∀ i, r i≤1)
    (hA : ∀ i, GinibreAffineMatrixControl (r i) C (t.left i) t.flatLeft (t.linearLeft i))
    (hB : ∀ i, GinibreAffineMatrixControl (r i) D (t.right i) t.flatRight (t.linearRight i))
    (s u : Bool) (i j : J) (e f : F × H) :
    let K := ‖t.scalar‖*(2*C*‖t.flatRight‖+2*‖t.flatLeft‖*D+4*C*D)
    ‖(t.actual-t.flat) (ginibreSiteEdgeLabel s i,e) (ginibreSiteEdgeLabel u j,f)‖≤K*r i ∧
      ‖(t.actual-t.flat-t.linear) (ginibreSiteEdgeLabel s i,e) (ginibreSiteEdgeLabel u j,f)‖≤K*(r i)^2 := by
  intro K
  have hK : 0≤K := by
    have hC := (hA i).constant_nonneg
    have hD := (hB i).constant_nonneg
    unfold K
    positivity
  simp only [actual,flat,linear,embed,Matrix.sub_apply,ginibreShiftedBlockPerturbation_apply_labels]
  split_ifs
  · exact ginibreAffineMatrixControl_tensor_entry (hA i) (hB i) (hr i) (hr₁ i) t.scalar e f
  · simp only [sub_zero,norm_zero]
    exact ⟨mul_nonneg hK (hr i),mul_nonneg hK (sq_nonneg _)⟩

theorem embed_apply_eq_zero_of_offset_ne (A : J → P) (s u : Bool) (i j : J) (e f : F × H)
    (h : j≠i+t.offset) :
    t.embed A (ginibreSiteEdgeLabel s i,e) (ginibreSiteEdgeLabel u j,f)=0 := by
  simp only [embed,ginibreShiftedBlockPerturbation_apply_labels,h,and_false,ite_false]

end GinibreShiftedTensorTerm

end NHBandPoisson
