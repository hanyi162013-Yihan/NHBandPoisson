module

public import NHBandPoisson.GinibreWeylDimension
public import Mathlib.Order.Preorder.Finite

/-! Strictly increasing integer frequencies index Weyl characters with
diagonal Haar convolution. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Classical

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F

abbrev GinibreWeylMode (k : ℕ) := {f : Fin k → ℤ // StrictMono f}

def ginibreWeylModeShift (a : GinibreWeylMode k) : ℤ :=
  -∑ i : F, |a.val i|

def ginibreWeylModeNat (a : GinibreWeylMode k) (i : F) : ℕ :=
  (a.val i-ginibreWeylModeShift a).toNat

theorem ginibreWeylMode_shift_add_nat (a : GinibreWeylMode k) (i : F) :
    ginibreWeylModeShift a + (ginibreWeylModeNat a i : ℤ) = a.val i := by
  have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : F ↦ |a.val j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h := neg_abs_le (a.val i)
  unfold ginibreWeylModeNat ginibreWeylModeShift
  rw [Int.toNat_of_nonneg (by linarith)]
  abel

private theorem ginibreWeylModeNat_injective (a : GinibreWeylMode k) :
    Function.Injective (ginibreWeylModeNat a) := by
  intro i j h
  apply a.property.injective
  rw [← ginibreWeylMode_shift_add_nat a i, ← ginibreWeylMode_shift_add_nat a j, h]

def ginibreWeylModeCharacter (a : GinibreWeylMode k) : U → ℂ :=
  ginibreUnitaryWeylCharacter (ginibreWeylModeShift a) (ginibreWeylModeNat a)

theorem continuous_ginibreWeylModeCharacter (a : GinibreWeylMode k) :
    Continuous (ginibreWeylModeCharacter a) :=
  continuous_ginibreUnitaryWeylCharacter _ _

theorem ginibreWeylModeCharacter_one_ne_zero (a : GinibreWeylMode k) :
    ginibreWeylModeCharacter a (1:U) ≠ 0 :=
  ginibreUnitaryWeylCharacter_one_ne_zero _ _ (ginibreWeylModeNat_injective a)

theorem ginibreWeylAlternant_eq_modeCharacter_mul_denominator (a : GinibreWeylMode k)
    (x : F → AddCircle (2*Real.pi)) :
    ginibreWeylAlternant a.val x =
      (Matrix.vandermonde fun i ↦ (AddCircle.toCircle (x i):ℂ)).det *
        ginibreWeylModeCharacter a (ginibreAngleDiagonalUnitary x) := by
  rw [ginibreWeylModeCharacter, ← ginibreWeylAlternant_eq_character_mul_denominator]
  congr 1
  funext i
  exact (ginibreWeylMode_shift_add_nat a i).symm

theorem det_ginibreWeylModeFrequencyMatch (a b : GinibreWeylMode k) :
    (Matrix.of fun i j : F ↦ if b.val i=a.val j then (1:ℂ) else 0).det =
      if a=b then 1 else 0 := by
  by_cases hab : a=b
  · subst b
    rw [ite_eq_left rfl]
    have h : (Matrix.of fun i j : F ↦ if a.val i=a.val j then (1:ℂ) else 0) =
        (1 : Matrix F F ℂ) := by
      ext i j
      simp [Matrix.one_apply, a.property.injective.eq_iff]
    rw [h,Matrix.det_one]
  · rw [ite_eq_right hab, Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro p _
    have hn : ∃ i : F, b.val (p i) ≠ a.val i := by
      by_contra h
      push Not at h
      have hmono : StrictMono p := by
        intro i j hij
        apply b.property.lt_iff_lt.mp
        rw [h, h]
        exact a.property hij
      apply hab
      apply Subtype.ext
      funext i
      simpa only [hmono.apply_eq] using (h i).symm
    obtain ⟨i, hi⟩ := hn
    have hz : (∏ j : F, (Matrix.of fun r s : F ↦ if b.val r=a.val s then (1:ℂ) else 0)
        (p j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hz,smul_zero]

theorem integral_ginibreWeylModeCharacter_convolution (a b : GinibreWeylMode k) (u : U) :
    (∫ v : U, ginibreWeylModeCharacter a v * ginibreWeylModeCharacter b (v⁻¹*u) ∂H) =
      if a=b then ginibreWeylModeCharacter a u / ginibreWeylModeCharacter a 1 else 0 := by
  unfold ginibreWeylModeCharacter
  rw [integral_ginibreUnitaryWeylCharacter_convolution _ _ _ _
    (ginibreWeylModeNat_injective a) (ginibreWeylModeNat_injective b)]
  simp_rw [ginibreWeylMode_shift_add_nat]
  rw [det_ginibreWeylModeFrequencyMatch]
  split
  · rename_i h; subst b; rw [one_mul]
  · rw [zero_mul]

def ginibreWeylModeDimension (a : GinibreWeylMode k) : ℝ :=
  (∏ i : F, ∏ j ∈ Finset.Ioi i, ((a.val j : ℝ)-(a.val i : ℝ))) /
    (∏ i : F, (i.val.factorial : ℝ))

theorem ginibreWeylModeDimension_pos (a : GinibreWeylMode k) :
    0 < ginibreWeylModeDimension a := by
  apply div_pos
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have h := a.property (Finset.mem_Ioi.mp hj)
    exact sub_pos.mpr (by exact_mod_cast h)
  · exact Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos)

theorem ginibreWeylModeCharacter_one (a : GinibreWeylMode k) :
    ginibreWeylModeCharacter a (1:U) = (ginibreWeylModeDimension a : ℂ) := by
  rw [ginibreWeylModeCharacter, ginibreUnitaryWeylCharacter_one_eq_vandermonde,
    Matrix.det_vandermonde]
  unfold ginibreWeylModeDimension
  push_cast
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  have h (i : F) : (ginibreWeylModeShift a : ℂ) + (ginibreWeylModeNat a i : ℂ) =
      (a.val i : ℂ) := by exact_mod_cast ginibreWeylMode_shift_add_nat a i
  rw [← h i, ← h j]
  ring

private theorem norm_ginibreIrreducibleCharacter_le (f : GinibreIrreducibleCharacter U) (u : U) :
    ‖f.val u‖ ≤ ‖f.val 1‖ := by
  obtain ⟨n, ρ, _, _, _, he⟩ := f.property
  rw [← he, ginibreUnitaryCharacter_one, Fintype.card_fin, Complex.norm_natCast]
  unfold ginibreUnitaryCharacter
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ i : Fin n, ‖(ρ u).val i i‖) ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ norm_complexUnitary_entry_le_one (ρ u) i i)
    _ = n := by simp

theorem ginibreWeylModeCharacter_eq_irreducible_or_neg (a : GinibreWeylMode k) :
    ∃ f : GinibreIrreducibleCharacter U, ginibreWeylModeCharacter a=f.val ∨
      ginibreWeylModeCharacter a=-f.val := by
  have hn : (∫ u : U, ginibreWeylModeCharacter a u *
      star (ginibreWeylModeCharacter a u) ∂H)=1 := by
    simpa only [ginibreWeylModeCharacter, Complex.star_def, mul_comm] using
      integral_ginibreUnitaryWeylCharacter_self _ _ (ginibreWeylModeNat_injective a)
  have hr : ginibreWeylModeCharacter a ∈ ginibreVirtualUnitaryCharacterRing U :=
    ginibreUnitaryWeylCharacter_mem_virtualRing _ _
  exact exists_ginibreIrreducibleCharacter_of_virtual_normOne H hr hn

theorem ginibreWeylModeCharacter_inv (a : GinibreWeylMode k) (u : U) :
    ginibreWeylModeCharacter a u⁻¹ = star (ginibreWeylModeCharacter a u) := by
  obtain ⟨f,h | h⟩ := ginibreWeylModeCharacter_eq_irreducible_or_neg a
  · exact congrFun h u⁻¹ |>.trans ((ginibreIrreducibleCharacter_inv f u).trans
      (congrArg star (congrFun h u).symm))
  · rw [h, Pi.neg_apply, Pi.neg_apply, ginibreIrreducibleCharacter_inv, star_neg]

theorem norm_ginibreWeylModeCharacter_le_dimension (a : GinibreWeylMode k) (u : U) :
    ‖ginibreWeylModeCharacter a u‖ ≤ ginibreWeylModeDimension a := by
  have hOne : ‖ginibreWeylModeCharacter a (1 : U)‖ = ginibreWeylModeDimension a := by
    rw [ginibreWeylModeCharacter_one, Complex.norm_real,
      Real.norm_of_nonneg (ginibreWeylModeDimension_pos a).le]
  rw [← hOne]
  obtain ⟨f,h | h⟩ := ginibreWeylModeCharacter_eq_irreducible_or_neg a
  · rw [h]
    exact norm_ginibreIrreducibleCharacter_le f u
  · rw [h]
    simpa only [Pi.neg_apply, norm_neg] using norm_ginibreIrreducibleCharacter_le f u

end NHBandPoisson
