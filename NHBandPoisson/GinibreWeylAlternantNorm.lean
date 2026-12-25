module

public import NHBandPoisson.GinibreUnitaryWrapVandermonde
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier orthogonality gives the exact squared norm of the Weyl
alternants. Specializing the frequencies to consecutive integers
normalizes the squared circular Vandermonde. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate BigOperators

namespace NHBandPoisson

local notation "T" => AddCircle (2*Real.pi)
local notation "ν" => (AddCircle.haarAddCircle : Measure T)
local notation "ω" => Measure.pi (fun _ : Fin _ ↦ ν)
local notation "χ" => (@fourier (2*Real.pi))

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

private theorem integral_ginibreWeyl_fourier_pair (m n : ℤ) :
    (∫ x : T, conj (χ m x)*χ n x ∂ν) = if m=n then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (@orthonormal_fourier (2*Real.pi) inferInstance)) m n
  rw [ContinuousMap.inner_toLp] at h
  simpa only [mul_comm] using h

def ginibreWeylAlternant {k : ℕ} (n : Fin k → ℤ) (x : Fin k → T) : ℂ :=
  (Matrix.of fun i j ↦ χ (n j) (x i)).det

private def ginibreWeylPermutationTerm {k : ℕ} (n : Fin k → ℤ) (σ : Equiv.Perm (Fin k))
    (x : Fin k → T) : ℂ :=
  (↑(Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, χ (n (σ i)) (x i)

private theorem ginibreWeylAlternant_eq_sum {k : ℕ} (n : Fin k → ℤ) (x : Fin k → T) :
    ginibreWeylAlternant n x = ∑ σ, ginibreWeylPermutationTerm n σ x := by
  unfold ginibreWeylAlternant
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

private theorem continuous_ginibreWeylPermutationTerm {k : ℕ} (n : Fin k → ℤ)
    (σ : Equiv.Perm (Fin k)) : Continuous (ginibreWeylPermutationTerm n σ) := by
  unfold ginibreWeylPermutationTerm
  exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (χ (n (σ i))).continuous.comp (continuous_apply i))

private theorem integral_ginibreWeylPermutationTerm_pair {k : ℕ} {n : Fin k → ℤ}
    (hn : Function.Injective n) (σ ρ : Equiv.Perm (Fin k)) :
    (∫ x : Fin k → T, conj (ginibreWeylPermutationTerm n σ x) *
      ginibreWeylPermutationTerm n ρ x ∂ω) = if σ=ρ then 1 else 0 := by
  classical
  let s (τ : Equiv.Perm (Fin k)) : ℂ := (↑(Equiv.Perm.sign τ : ℤˣ) : ℤ)
  have hF (x : Fin k → T) : conj (ginibreWeylPermutationTerm n σ x) *
      ginibreWeylPermutationTerm n ρ x =
      (conj (s σ)*s ρ)*(∏ i, conj (χ (n (σ i)) (x i))*χ (n (ρ i)) (x i)) := by
    unfold ginibreWeylPermutationTerm
    rw [map_mul,map_prod,Finset.prod_mul_distrib]
    change (conj (s σ)*(∏ i, conj (χ (n (σ i)) (x i))))*(s ρ*(∏ i, χ (n (ρ i)) (x i))) = _
    ac_rfl
  simp_rw [hF]
  rw [integral_const_mul,integral_fin_nat_prod_eq_prod
    (μ := fun _ : Fin k ↦ ν) (fun i x ↦ conj (χ (n (σ i)) x)*χ (n (ρ i)) x)]
  simp_rw [integral_ginibreWeyl_fourier_pair]
  by_cases h : σ=ρ
  · subst ρ
    have hsgn : s σ=1 ∨ s σ=-1 := by
      have hi := Int.isUnit_eq_one_or (Equiv.Perm.sign σ).isUnit
      rcases hi with hi | hi
      · exact Or.inl (by dsimp [s]; exact_mod_cast hi)
      · exact Or.inr (by dsimp [s]; exact_mod_cast hi)
    rcases hsgn with hsgn | hsgn <;> simp [hsgn]
  · obtain ⟨i,hi⟩ : ∃ i, σ i ≠ ρ i := by
      by_contra! h'
      exact h (Equiv.ext h')
    have hzero : (∏ i, if n (σ i)=n (ρ i) then (1:ℂ) else 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fun hEq ↦ hi (hn hEq))
    rw [hzero,mul_zero,ite_eq_right h]

theorem integral_ginibreWeylAlternant_norm_sq {k : ℕ} {n : Fin k → ℤ} (hn : Function.Injective n) :
    (∫ x : Fin k → T, ‖ginibreWeylAlternant n x‖^2 ∂ω) = (k.factorial:ℝ) := by
  classical
  let f (σ ρ : Equiv.Perm (Fin k)) (x : Fin k → T) :=
    conj (ginibreWeylPermutationTerm n σ x)*ginibreWeylPermutationTerm n ρ x
  have hF (σ ρ : Equiv.Perm (Fin k)) : Integrable (f σ ρ) ω :=
    ((Complex.continuous_conj.comp (continuous_ginibreWeylPermutationTerm n σ)).mul
      (continuous_ginibreWeylPermutationTerm n ρ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (x : Fin k → T) : conj (ginibreWeylAlternant n x)*ginibreWeylAlternant n x =
      ∑ σ, ∑ ρ, f σ ρ x := by
    rw [ginibreWeylAlternant_eq_sum,map_sum,Finset.sum_mul]
    simp_rw [Finset.mul_sum,f]
  have hI : (∫ x : Fin k → T, conj (ginibreWeylAlternant n x)*ginibreWeylAlternant n x ∂ω) =
      (k.factorial:ℂ) := by
    simp_rw [hA]
    rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun ρ _ ↦ hF σ ρ))]
    simp_rw [integral_finsetSum _ (fun _ _ ↦ hF _ _)]
    simp [f,integral_ginibreWeylPermutationTerm_pair hn,
      Fintype.card_perm]
  have hInt : Integrable (fun x ↦ conj (ginibreWeylAlternant n x)*ginibreWeylAlternant n x) ω := by
    simp_rw [hA]
    exact integrable_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun ρ _ ↦ hF σ ρ))
  have hR := congrArg (RCLike.re (K:=ℂ)) hI
  rw [← integral_re hInt] at hR
  change (∫ x : Fin k → T, (conj (ginibreWeylAlternant n x)*ginibreWeylAlternant n x).re ∂ω) =
    (k.factorial:ℂ).re at hR
  simpa only [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,Complex.natCast_re] using hR

theorem ginibreWeylAlternant_eq_circularVandermonde {k : ℕ} (x : Fin k → T) :
    ginibreWeylAlternant (fun i ↦ (i.val:ℤ)) x =
      (Matrix.vandermonde (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det := by
  unfold ginibreWeylAlternant
  apply congrArg Matrix.det
  ext i j
  change χ (j.val:ℤ) (x i) = ((AddCircle.toCircle (x i):ℂ)^j.val)
  rw [fourier_apply,AddCircle.toCircle_zsmul,Circle.coe_zpow,zpow_natCast]

theorem integral_ginibreCircularVandermonde_norm_sq (k : ℕ) :
    (∫ x : Fin k → T, ‖(Matrix.vandermonde
      (fun i ↦ (AddCircle.toCircle (x i):ℂ))).det‖^2 ∂ω) = (k.factorial:ℝ) := by
  simp_rw [← ginibreWeylAlternant_eq_circularVandermonde]
  exact integral_ginibreWeylAlternant_norm_sq (fun i j h ↦ Fin.ext (Int.ofNat_inj.mp h))

end NHBandPoisson
