module

public import NHBandPoisson.GinibreUnitaryRepresentationAlgebra
public import NHBandPoisson.GinibreUnitaryWeylCharacter
public import NHBandPoisson.GinibreExteriorUnitaryRepresentation

/-! The integer alternant quotient is a virtual character of continuous
unitary representations. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable (G : Type*) [Group G] [TopologicalSpace G]

def ginibreUnitaryCharacterSemiring : Subsemiring (G → ℂ) where
  carrier := {f | ∃ (n : ℕ) (ρ : G →* ComplexUnitary (Fin n)),
    Continuous ρ ∧ ginibreUnitaryCharacter ρ = f}
  zero_mem' := by
    refine ⟨0, 1, continuous_const, ?_⟩
    ext g
    simp [ginibreUnitaryCharacter, Matrix.trace]
  one_mem' := by
    refine ⟨1, 1, continuous_const, ?_⟩
    ext g
    simp [ginibreUnitaryCharacter, Matrix.trace]
  add_mem' := by
    rintro f h ⟨i, ρ, hρ, rfl⟩ ⟨j, σ, hσ, rfl⟩
    let e := Fintype.equivFin (Fin i ⊕ Fin j)
    refine ⟨_, (ginibreUnitaryReindex e).toMonoidHom.comp (ginibreUnitaryDirectSum ρ σ),
      (continuous_ginibreUnitaryReindex e).comp (continuous_ginibreUnitaryDirectSum hρ hσ), ?_⟩
    rw [ginibreUnitaryCharacter_reindex, ginibreUnitaryCharacter_directSum]
  mul_mem' := by
    rintro f h ⟨i, ρ, hρ, rfl⟩ ⟨j, σ, hσ, rfl⟩
    let e := Fintype.equivFin (Fin i × Fin j)
    refine ⟨_, (ginibreUnitaryReindex e).toMonoidHom.comp (ginibreUnitaryTensor ρ σ),
      (continuous_ginibreUnitaryReindex e).comp (continuous_ginibreUnitaryTensor hρ hσ), ?_⟩
    rw [ginibreUnitaryCharacter_reindex, ginibreUnitaryCharacter_tensor]

variable {G}

theorem ginibreUnitaryCharacter_mem_semiring {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : G →* ComplexUnitary I} (hρ : Continuous ρ) :
    ginibreUnitaryCharacter ρ ∈ ginibreUnitaryCharacterSemiring G := by
  let e := Fintype.equivFin I
  exact ⟨_, (ginibreUnitaryReindex e).toMonoidHom.comp ρ, (continuous_ginibreUnitaryReindex e).comp hρ,
    ginibreUnitaryCharacter_reindex e ρ⟩

variable (G)

def ginibreVirtualUnitaryCharacterRing : Subring (G → ℂ) where
  carrier := {f | ∃ a ∈ ginibreUnitaryCharacterSemiring G,
    ∃ b ∈ ginibreUnitaryCharacterSemiring G, a-b=f}
  zero_mem' := ⟨0, (ginibreUnitaryCharacterSemiring G).zero_mem,
    0, (ginibreUnitaryCharacterSemiring G).zero_mem, sub_zero _⟩
  one_mem' := ⟨1, (ginibreUnitaryCharacterSemiring G).one_mem,
    0, (ginibreUnitaryCharacterSemiring G).zero_mem, sub_zero _⟩
  neg_mem' := by
    rintro f ⟨a, ha, b, hb, rfl⟩
    exact ⟨b,hb,a,ha,(neg_sub _ _).symm⟩
  add_mem' := by
    rintro f h ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    let S := ginibreUnitaryCharacterSemiring G
    exact ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,by abel⟩
  mul_mem' := by
    rintro f h ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    let S := ginibreUnitaryCharacterSemiring G
    exact ⟨a*c+b*d,S.add_mem (S.mul_mem ha hc) (S.mul_mem hb hd),
      a*d+b*c,S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc),by ring⟩

variable {G}

theorem ginibreUnitaryCharacter_mem_virtualRing {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : G →* ComplexUnitary I} (hρ : Continuous ρ) :
    ginibreUnitaryCharacter ρ ∈ ginibreVirtualUnitaryCharacterRing G :=
  ⟨_, ginibreUnitaryCharacter_mem_semiring hρ,
    0, (ginibreUnitaryCharacterSemiring G).zero_mem, sub_zero _⟩

theorem exists_ginibreVirtualUnitaryCharacter_difference {f : G → ℂ}
    (hf : f ∈ ginibreVirtualUnitaryCharacterRing G) :
    ∃ (a b : ℕ) (ρ : G →* ComplexUnitary (Fin a)) (σ : G →* ComplexUnitary (Fin b)),
      Continuous ρ ∧ Continuous σ ∧ ginibreUnitaryCharacter ρ - ginibreUnitaryCharacter σ = f := by
  rcases hf with ⟨_, ⟨a, ρ, hρ, rfl⟩, _, ⟨b, σ, hσ, rfl⟩, rfl⟩
  exact ⟨a,b,ρ,σ,hρ,hσ,rfl⟩

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreCharpolyCoeff_mem_virtualRing (i : Fin k) :
    (fun u : U ↦ u.val.charpoly.coeff i.val) ∈ ginibreVirtualUnitaryCharacterRing U := by
  let r := k-i.val
  have hr : r≤k := Nat.sub_le ..
  have hkr : k-r=i.val := by dsimp [r]; omega
  let R := ginibreVirtualUnitaryCharacterRing U
  have hρ := ginibreUnitaryCharacter_mem_virtualRing
    (continuous_ginibreExteriorRepresentation (k:=k) r)
  have hpow : (-1 : U → ℂ)^r ∈ R := R.pow_mem (R.neg_mem R.one_mem) _
  convert R.mul_mem hpow hρ using 1
  funext u
  change u.val.charpoly.coeff i.val = (-1 : ℂ)^r * (ginibreExteriorMatrix r u.val).trace
  simpa only [hkr] using charpoly_coeff_eq_ginibreExteriorTrace r hr u.val

theorem ginibreUnitaryWeylCharacter_mem_virtualRing (m : ℤ) (n : Fin k → ℕ) :
    ginibreUnitaryWeylCharacter m n ∈ ginibreVirtualUnitaryCharacterRing U := by
  let R := ginibreVirtualUnitaryCharacterRing U
  let C (i : Fin k) : R := ⟨fun u ↦ u.val.charpoly.coeff i.val,
    ginibreCharpolyCoeff_mem_virtualRing i⟩
  let P : R := MvPolynomial.eval₂ (Int.castRingHom R) C (ginibreUniversalWeylCharacter n)
  have hD := ginibreUnitaryCharacter_mem_virtualRing
    (continuous_ginibreUnitaryDeterminantPower (I:=Fin k) m)
  convert R.mul_mem hD P.property using 1
  funext u
  have hP := MvPolynomial.map_eval₂Hom (Int.castRingHom R) C
    ((Pi.evalRingHom (fun _ : U ↦ ℂ) u).comp R.subtype) (ginibreUniversalWeylCharacter n)
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Subring.subtype_apply,
    MvPolynomial.coe_eval₂Hom] at hP
  have hcast : ((Pi.evalRingHom (fun _ : U ↦ ℂ) u).comp R.subtype).comp (Int.castRingHom R)
      = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [hcast] at hP
  change (P : U → ℂ) u = _ at hP
  rw [ginibreUnitaryWeylCharacter_eq_integerPolynomial]
  change _ = ginibreUnitaryCharacter (ginibreUnitaryDeterminantPower m) u * (P : U → ℂ) u
  rw [ginibreUnitaryCharacter_determinantPower, hP]

end NHBandPoisson
