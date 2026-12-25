module

public import NHBandPoisson.GinibreVirtualCharacterNormOne
public import NHBandPoisson.GinibreWeylCharacterOrthogonality

/-! Each injective Weyl alternant yields a signed irreducible character,
so its translated Haar integral is fixed by its Haar inner product. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Classical

namespace NHBandPoisson

section Virtual

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [MeasurableMul G] [Measure.IsMulLeftInvariant μ]

private theorem exists_signed_irreducible {f : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G)
    (hn : (∫ g, f g * star (f g) ∂μ)=1) :
    ∃ (a : GinibreIrreducibleCharacter G) (s : ℂ), s ≠ 0 ∧ star s = s ∧
      f = (fun g ↦ s * a.val g) := by
  obtain ⟨a, ha | ha⟩ := exists_ginibreIrreducibleCharacter_of_virtual_normOne μ hf hn
  · refine ⟨a, 1, one_ne_zero, star_one _, ?_⟩
    simpa using ha
  · refine ⟨a, -1, neg_ne_zero.mpr one_ne_zero, by simp, ?_⟩
    rw [ha]
    funext g
    simp [Pi.neg_apply]

theorem ginibreVirtualCharacter_one_ne_zero {f : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G)
    (hn : (∫ g, f g * star (f g) ∂μ)=1) : f 1 ≠ 0 := by
  obtain ⟨a, s, hs, _, he⟩ := exists_signed_irreducible μ hf hn
  rw [he]
  exact mul_ne_zero hs (ginibreIrreducibleCharacter_one_ne_zero a)

theorem integral_ginibreVirtualCharacter_normOne_convolution
    {f h : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G)
    (hh : h ∈ ginibreVirtualUnitaryCharacterRing G)
    (hfn : (∫ g, f g * star (f g) ∂μ)=1)
    (hhn : (∫ g, h g * star (h g) ∂μ)=1) (g : G) :
    (∫ x, f x * h (x⁻¹*g) ∂μ) =
      (∫ x, f x * star (h x) ∂μ) * (h g / h 1) := by
  obtain ⟨a, s, _, _, he⟩ := exists_signed_irreducible μ hf hfn
  obtain ⟨b, t, ht, htStar, hd⟩ := exists_signed_irreducible μ hh hhn
  rw [he, hd]
  have h1 (x : G) : (s * a.val x) * (t * b.val (x⁻¹*g)) =
      (s*t) * (a.val x * b.val (x⁻¹*g)) := by ring
  have h2 (x : G) : (s * a.val x) * star (t * b.val x) =
      (s*t) * (a.val x * star (b.val x)) := by
    rw [star_mul, htStar]
    ring
  simp_rw [h1, h2, integral_const_mul, integral_ginibreIrreducibleCharacter_convolution,
    integral_ginibreIrreducibleCharacter_pair, mul_div_mul_left _ _ ht]
  split
  · rename_i heq
    subst b
    rw [mul_one]
  · simp

end Virtual

variable {k : ℕ}
local notation "F" => Fin k
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F

private theorem integral_ginibreWeylCharacter_norm (m : ℤ) (n : F → ℕ)
    (hn : Function.Injective n) :
    (∫ u : U, ginibreUnitaryWeylCharacter m n u * star (ginibreUnitaryWeylCharacter m n u) ∂H) = 1 := by
  simpa only [Complex.star_def, mul_comm] using integral_ginibreUnitaryWeylCharacter_self m n hn

theorem ginibreUnitaryWeylCharacter_one_ne_zero (m : ℤ) (n : F → ℕ)
    (hn : Function.Injective n) :
    ginibreUnitaryWeylCharacter m n (1 : U) ≠ 0 :=
  ginibreVirtualCharacter_one_ne_zero H (ginibreUnitaryWeylCharacter_mem_virtualRing m n)
    (integral_ginibreWeylCharacter_norm m n hn)

theorem integral_ginibreUnitaryWeylCharacter_convolution
    (a b : ℤ) (m n : F → ℕ) (hm : Function.Injective m) (hn : Function.Injective n) (u : U) :
    (∫ v : U, ginibreUnitaryWeylCharacter a m v * ginibreUnitaryWeylCharacter b n (v⁻¹*u) ∂H) =
      (Matrix.of fun i j : F ↦ if b+(n i:ℤ)=a+(m j:ℤ) then (1:ℂ) else 0).det *
        (ginibreUnitaryWeylCharacter b n u / ginibreUnitaryWeylCharacter b n 1) := by
  rw [integral_ginibreVirtualCharacter_normOne_convolution H
    (ginibreUnitaryWeylCharacter_mem_virtualRing a m)
    (ginibreUnitaryWeylCharacter_mem_virtualRing b n)
    (integral_ginibreWeylCharacter_norm a m hm)
    (integral_ginibreWeylCharacter_norm b n hn)]
  have he := integral_ginibreUnitaryWeylCharacter_pair b a n m
  simpa only [Complex.star_def, mul_comm] using congrArg
    (fun z : ℂ ↦ z * (ginibreUnitaryWeylCharacter b n u / ginibreUnitaryWeylCharacter b n 1)) he

end NHBandPoisson
