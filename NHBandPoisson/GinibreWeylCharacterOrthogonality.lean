module

public import NHBandPoisson.GinibreUnitaryWeylCharacter
public import NHBandPoisson.GinibreUnitaryWeylIntegration
public import NHBandPoisson.GinibreAlternatingKernelComposition

/-! Weyl integration and Fourier orthogonality compute the Haar inner
products of the normalized alternant characters. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "H" => complexUnitaryHaar F
local notation "ν" => (AddCircle.haarAddCircle : Measure A)
local notation "ω" => Measure.pi (fun _ : F ↦ ν)
local notation "ψ" => (@fourier (2*Real.pi))

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

private theorem integral_ginibreFourier_pair (m n : ℤ) :
    (∫ x : A, conj (ψ m x)*ψ n x ∂ν) = if m=n then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (@orthonormal_fourier (2*Real.pi) inferInstance)) m n
  rw [ContinuousMap.inner_toLp] at h
  simpa only [mul_comm] using h

theorem integral_ginibreWeylAlternant_pair (m n : F → ℤ) :
    (∫ x : F → A, conj (ginibreWeylAlternant m x)*ginibreWeylAlternant n x ∂ω) =
      (k.factorial:ℂ)*(Matrix.of fun i j ↦ if m i=n j then (1:ℂ) else 0).det := by
  let f (i : F) (x : A) := conj (ψ (m i) x)
  let g (j : F) (x : A) := ψ (n j) x
  have hF (i j : F) : Integrable (fun x ↦ f i x*g j x) ν :=
    ((Complex.continuous_conj.comp (ψ (m i)).continuous).mul (ψ (n j)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_ginibreAlternatingKernel_comp ν f g hF
  have hEval (i j : F) : (∫ x : A, f i x*g j x ∂ν)=if m i=n j then (1:ℂ) else 0 :=
    integral_ginibreFourier_pair (m i) (n j)
  have hL (x : F → A) : (Matrix.of fun i j ↦ f j (x i)).det =
      conj (ginibreWeylAlternant m x) := by
    unfold ginibreWeylAlternant
    rw [RingHom.map_det]
    rfl
  simp_rw [hL,hEval] at h
  exact h

theorem integral_ginibreUnitaryHaar_class_function (f : U → ℂ) (hf : Continuous f)
    (hClass : ∀ u v : U, f (u*v*u⁻¹)=f v) :
    (∫ u : U, f u ∂H) = ∫ x : F → A, f (ginibreAngleDiagonalUnitary x) ∂ginibreCircularWeylLaw k := by
  let g (p : (F → A) × U) := f (ginibreUnitaryAngleOrbit p.1 p.2)
  have hg := hf.comp (continuous_ginibreUnitaryAngleOrbit (k:=k))
  have hG : Integrable g ((ginibreCircularWeylLaw k).prod H) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ginibreUnitaryWeylOrbitalLaw_eq_haar,ginibreUnitaryWeylOrbitalLaw,
    integral_map continuous_ginibreUnitaryAngleOrbit.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, g p ∂(ginibreCircularWeylLaw k).prod H)=_
  rw [integral_prod g hG]
  simp_rw [g,ginibreUnitaryAngleOrbit,hClass,integral_const,probReal_univ,one_smul]

theorem integral_ginibreUnitaryWeylCharacter_pair (a b : ℤ) (m n : F → ℕ) :
    (∫ u : U, conj (ginibreUnitaryWeylCharacter a m u)*ginibreUnitaryWeylCharacter b n u ∂H) =
      (Matrix.of fun i j ↦ if a+(m i:ℤ)=b+(n j:ℤ) then (1:ℂ) else 0).det := by
  let C (u : U) := conj (ginibreUnitaryWeylCharacter a m u)*ginibreUnitaryWeylCharacter b n u
  change (∫ u : U, C u ∂H)=_
  have hC : Continuous C := (Complex.continuous_conj.comp
    (continuous_ginibreUnitaryWeylCharacter a m)).mul (continuous_ginibreUnitaryWeylCharacter b n)
  have he (u v : U) : C (u*v*u⁻¹)=C v := by
    unfold C
    rw [ginibreUnitaryWeylCharacter_conj,ginibreUnitaryWeylCharacter_conj]
  rw [integral_ginibreUnitaryHaar_class_function C hC he,ginibreCircularWeylLaw,
    integral_smul_measure]
  have hW : Measurable (fun θ : F → A ↦ ENNReal.ofReal (ginibreCircularWeylWeight θ)) :=
    continuous_ginibreCircularWeylWeight.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hW (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hA (x : F → A) :
      (ENNReal.ofReal (ginibreCircularWeylWeight x)).toReal • C (ginibreAngleDiagonalUnitary x) =
      conj (ginibreWeylAlternant (fun i ↦ a+(m i:ℤ)) x)*ginibreWeylAlternant (fun j ↦ b+(n j:ℤ)) x := by
    let Δ := (Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det
    have hPos : 0≤ginibreCircularWeylWeight x := sq_nonneg _
    rw [ENNReal.toReal_ofReal hPos,Complex.real_smul,
      ginibreWeylAlternant_eq_character_mul_denominator,ginibreWeylAlternant_eq_character_mul_denominator,map_mul]
    have h' : (ginibreCircularWeylWeight x:ℂ)=conj Δ*Δ := by
      change ((‖Δ‖^2:ℝ):ℂ)=_
      rw [Complex.ofReal_pow]
      exact (Complex.conj_mul' Δ).symm
    rw [h']
    unfold C Δ
    ac_rfl
  simp_rw [hA,integral_ginibreWeylAlternant_pair]
  have hNat : (k.factorial:ℝ)≠0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,← mul_assoc,inv_mul_cancel₀]
  · exact one_mul _
  · exact_mod_cast hNat

theorem integral_ginibreUnitaryWeylCharacter_self (a : ℤ) (m : F → ℕ)
    (hm : Function.Injective m) :
    (∫ u : U, conj (ginibreUnitaryWeylCharacter a m u)*ginibreUnitaryWeylCharacter a m u ∂H)=1 := by
  rw [integral_ginibreUnitaryWeylCharacter_pair]
  have h : (Matrix.of fun i j ↦ if a+(m i:ℤ)=a+(m j:ℤ) then (1:ℂ) else 0)=(1 : Matrix F F ℂ) := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simp
    · have he : a+(m i:ℤ)≠a+(m j:ℤ) := by
        intro he
        exact hij (hm (Int.ofNat_inj.mp (add_left_cancel he)))
      rw [ite_eq_right he,ite_eq_right hij]
  rw [h,Matrix.det_one]

end NHBandPoisson
