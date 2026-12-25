module

public import NHBandPoisson.GinibreOrbitalRealIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! Right Haar averaging over the corner stabilizer can be performed inside the orbital integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory

namespace NHBandPoisson

variable {n : ℕ}
local notation "I" => Fin n
local notation "J" => I ⊕ Fin 1
local notation "U" => ComplexUnitary J
local notation "V" => ComplexUnitary I

def ginibreOrbitalBlockUnitary (v : V) : U :=
  ⟨Matrix.fromBlocks v.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    rw [Unitary.mem_iff]
    constructor <;>
      simp [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply,complexUnitary_conjTranspose_mul,
        complexUnitary_mul_conjTranspose,Matrix.fromBlocks_one]⟩

theorem continuous_ginibreOrbitalBlockUnitary : Continuous (ginibreOrbitalBlockUnitary (n:=n)) := by
  have h : Continuous fun v : V ↦
      Matrix.fromBlocks v.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  exact h.subtype_mk _

theorem integral_ginibreOrbitalRightAverage (f : U → ℝ) (hf : Continuous f) :
    (∫ u, f u ∂complexUnitaryHaar J) =
      ∫ u, (∫ v, f (u*ginibreOrbitalBlockUnitary v) ∂complexUnitaryHaar I) ∂complexUnitaryHaar J := by
  have hCont : Continuous (fun p : U × V ↦ f (p.1*ginibreOrbitalBlockUnitary p.2)) :=
    hf.comp (continuous_fst.mul (continuous_ginibreOrbitalBlockUnitary.comp continuous_snd))
  have hComp : HasCompactSupport (fun p : U × V ↦ f (p.1*ginibreOrbitalBlockUnitary p.2)) :=
    isClosed_closure.isCompact
  rw [integral_integral_swap_of_hasCompactSupport hCont hComp]
  simp_rw [integral_mul_right_eq_self]
  simp

theorem ginibreOrbitalBlockUnitary_conj_blocks (v : V) (M : Matrix J J ℂ) :
    (ginibreOrbitalBlockUnitary v).valᴴ*M*(ginibreOrbitalBlockUnitary v).val =
      Matrix.fromBlocks (v.valᴴ*M.toBlocks₁₁*v.val) (v.valᴴ*M.toBlocks₁₂)
        (M.toBlocks₂₁*v.val) M.toBlocks₂₂ := by
  change (Matrix.fromBlocks v.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ*M*
      Matrix.fromBlocks v.val 0 0 1=_
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]

theorem trace_ginibreOrbitalDiagonalPairBlock (M : Matrix J J ℂ) (x : Fin (n+1) → ℝ) :
    (M*Matrix.diagonal (fun j : J ↦ (x (finSumFinEquiv j):ℂ))).trace =
      (M.toBlocks₁₁*Matrix.diagonal (fun i : I ↦ (x i.castSucc:ℂ))).trace +
        M (.inr 0) (.inr 0)*(x (Fin.last n):ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Fintype.sum_sum_type,
    Matrix.toBlocks₁₁,Fintype.sum_unique,Fin.default_eq_zero]
  have hr : (finSumFinEquiv (.inr (0:Fin 1)):Fin (n+1))=Fin.last n :=
    by simpa only [finSumFinEquiv_symm_last] using
      (finSumFinEquiv : J ≃ Fin (n+1)).apply_symm_apply (Fin.last n)
  rw [hr]
  rfl

theorem trace_ginibreOrbitalCornerFull (a : Fin (n+1) → ℝ) (u : U) :
    (ginibreOrbitalCornerFull a u).trace=(∑ i, a i:ℝ) := by
  rw [ginibreOrbitalCornerFull,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    complexUnitary_mul_conjTranspose,Matrix.one_mul,Matrix.trace_diagonal,Complex.ofReal_sum]
  exact Fintype.sum_equiv (finSumFinEquiv : J ≃ Fin (n+1)) _ _ (fun _ ↦ rfl)

theorem ginibreOrbitalCornerFull_last_eq (a : Fin (n+1) → ℝ) (u : U) :
    ginibreOrbitalCornerFull a u (.inr 0) (.inr 0) =
      (∑ i, a i:ℝ)-(ginibreOrbitalCorner a u).trace := by
  have h := trace_ginibreOrbitalCornerFull a u
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Fintype.sum_unique,
    Fin.default_eq_zero] at h
  change (ginibreOrbitalCorner a u).trace + ginibreOrbitalCornerFull a u (.inr 0) (.inr 0)=_ at h
  exact eq_sub_of_add_eq' h

end NHBandPoisson
