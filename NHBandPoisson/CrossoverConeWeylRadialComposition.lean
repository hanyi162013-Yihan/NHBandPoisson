module

public import NHBandPoisson.CrossoverConeWeylRadialLaw
public import NHBandPoisson.CrossoverConeGaussianComposition

/-! The symmetrized radial density is closed under composition.
This is the Weyl transform of the alternating Gaussian semigroup. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory
open scoped BigOperators

namespace NHBandPoisson

private theorem not_injective_of_crossoverConeWeylDenominator_eq_zero {k : ℕ}
    (y : Fin k→ℝ) (h : crossoverConeWeylDenominator y=0) : ¬Injective y := by
  rw [crossoverConeWeylDenominator_eq_vandermonde] at h
  have hV := (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  obtain ⟨i,j,hij,hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hV
  exact Function.not_injective_iff.mpr ⟨i,j,Real.exp_injective hij,hne⟩

private theorem crossoverConeGaussianAlternant_eq_zero_of_not_injective {k : ℕ} (T : ℝ)
    (x y : Fin k→ℝ) (h : ¬Injective y) :
    crossoverConeGaussianAlternant T x y=0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h
  unfold crossoverConeGaussianAlternant
  apply Matrix.det_zero_of_row_eq hne
  funext d
  simp only [Matrix.of_apply,hij]

set_option maxHeartbeats 7800000 in
theorem integral_crossoverConeWeylRadialDensity_comp {k : ℕ} {S T : ℝ} (hS : 0<S) (hT : 0<T)
    {x : Fin k→ℝ} (hx : StrictMono x) (z : Fin k→ℝ) :
    (∫ y : Fin k→ℝ,crossoverConeWeylRadialDensity S x y*crossoverConeWeylRadialDensity T y z
      ∂Measure.pi (fun _ : Fin k ↦ (volume:Measure ℝ)))=crossoverConeWeylRadialDensity (S+T) x z := by
  let ρ := ginibreWeylZeroEnergy k
  let N := (k.factorial:ℝ)
  let d := crossoverConeWeylDenominator x
  let E := Real.exp (-(S+T)*ρ/2)
  let c := E*crossoverConeWeylDenominator z/(N^2*d)
  have hN : N≠0 := by unfold N; positivity
  have hd : d≠0 := (crossoverConeWeylDenominator_pos hx).ne'
  have hCancel (y : Fin k→ℝ) : crossoverConeWeylRadialDensity S x y*crossoverConeWeylRadialDensity T y z=
      c*(crossoverConeGaussianAlternant S x y*crossoverConeGaussianAlternant T y z) := by
    by_cases hy : crossoverConeWeylDenominator y=0
    · have hG := crossoverConeGaussianAlternant_eq_zero_of_not_injective S x y
        (not_injective_of_crossoverConeWeylDenominator_eq_zero y hy)
      unfold crossoverConeWeylRadialDensity
      rw [hG,zero_mul,mul_zero,zero_mul,zero_mul,mul_zero]
    · have hExp : Real.exp (-S*ρ/2)*Real.exp (-T*ρ/2)=E := by
        rw [← Real.exp_add]
        unfold E
        congr 1
        ring
      change (Real.exp (-S*ρ/2)/(N*d)*
        (crossoverConeGaussianAlternant S x y*crossoverConeWeylDenominator y))*
        (Real.exp (-T*ρ/2)/(N*crossoverConeWeylDenominator y)*
          (crossoverConeGaussianAlternant T y z*crossoverConeWeylDenominator z))=_
      unfold c
      rw [← hExp]
      field_simp [hN,hd,hy]
  simp_rw [hCancel]
  rw [integral_const_mul,integral_crossoverConeGaussianAlternant_comp hS hT]
  change c*(N*crossoverConeGaussianAlternant (S+T) x z)=
    E/(N*d)*(crossoverConeGaussianAlternant (S+T) x z*crossoverConeWeylDenominator z)
  unfold c
  field_simp [hN,hd]

end NHBandPoisson
