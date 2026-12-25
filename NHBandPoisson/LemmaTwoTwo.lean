module

public import NHBandPoisson.ProfileHessianBound
public import NHBandPoisson.ProfileKernelPositiveMass

/-! Lemma 2.2 for the actual ring and open-chain profile laws.
The displayed densities omit only their spectral normalization factors. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem ringProfileDensity_nonnegativePolynomial (a : Fin W) (z : ℂ) (hz : ‖z‖≤1) :
    ∃ P : MvPolynomial (Fin (n+1)) ℝ, (∀ m,0≤P.coeff m) ∧
      ∀ x : Fin n → ℝ,
        let μ := pinnedProfileMass x
        let S (j : Fin (n+1)) := alignedRowMass a μ (j,a)
        alignedProfileDensity a z x =
          Real.exp (-(W:ℝ)*periodicEnergy (‖z‖^2) (pinnedIncrementEquiv n x).val)*
            MvPolynomial.eval μ P / (∏ j, μ j*(S j)^(5*W)) := by
  obtain ⟨P,hP,hEval⟩ := alignedMinorMassNumerator_hasPolynomial (n := n) a z hz
  refine ⟨P,hP,?_⟩
  intro x μ S
  have hS : (∏ j,S j^(5*W))≠0 :=
    (Finset.prod_pos fun j _ ↦ pow_pos (alignedRowMass_pos a μ (pinnedProfileMass_pos x) (j,a)) _).ne'
  have hμ : (∏ j,μ j)≠0 := (Finset.prod_pos fun j _ ↦ pinnedProfileMass_pos x j).ne'
  have hEval' : MvPolynomial.eval μ P=(∏ j,S j^(5*W))*(alignedMinorExpansion 0 a z μ).re := hEval x
  rw [hEval',Finset.prod_mul_distrib]
  change _*_/(∏ j,μ j)=_
  field_simp
  ring

theorem openProfileDensity_nonnegativePolynomial (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) :
    ∃ P : MvPolynomial (Fin (n+1)) ℝ, (∀ m,0≤P.coeff m) ∧
      ∀ x : Fin n → ℝ,
        let μ := pinnedProfileMass x
        let S := openAlignedMass μ
        openProfileDensity k z x =
          Real.exp (-((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) (pathLogMassIncrements μ))*
            MvPolynomial.eval μ P / (∏ j, μ j*(S j)^(5*(k+1))) := by
  obtain ⟨P,hP,hEval⟩ := openAlignedMassNumerator_hasPolynomial (n := n) (0 : Fin (k+1)) z hz
  refine ⟨P,hP,?_⟩
  intro x μ S
  have hS : (∏ j,S j^(5*(k+1)))≠0 :=
    (Finset.prod_pos fun j _ ↦ pow_pos (openAlignedMass_pos μ (pinnedProfileMass_pos x) j) _).ne'
  have hμ : (∏ j,μ j)≠0 := (Finset.prod_pos fun j _ ↦ pinnedProfileMass_pos x j).ne'
  have hEval' : MvPolynomial.eval μ P=(∏ j,S j^(5*(k+1)))*
      (determinantMoment (openScaledAlignedMoments 0 (0 : Fin (k+1)) z μ)).re := hEval x
  rw [hEval',Finset.prod_mul_distrib]
  change _*_/(∏ j,μ j)=_
  field_simp
  ring

end NHBandPoisson
