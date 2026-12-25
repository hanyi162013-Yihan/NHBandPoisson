module

public import NHBandPoisson.CrossoverConeShearSpectrumReadout
public import NHBandPoisson.CrossoverConeSpectralEulerGenerator
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Data.List.GetD

/-! Differentiating a test of the sorted logarithmic spectrum along
a Cholesky shear gives the pairwise term in the radial generator. -/

@[expose] public noncomputable section

open Filter Function Polynomial
open scoped Topology

namespace NHBandPoisson

local notation "V[" k "]" => Fin k → ℝ

/-- Increasing logarithmic eigenvalue readout. For a Hermitian matrix
the list has the size of the matrix, so every index is in range. -/
def crossoverConeSortedLogSpectrum {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : V[k] :=
  fun i ↦ ((A.charpoly.roots.map (fun z ↦ Real.log z.re)).sort (· ≤ ·)).getD i.val 0

private def coneShearLogCurve {k : ℕ} (x : V[k]) (p : FlagLowerEntry k) (u : ℝ) : V[k] :=
  fun i ↦
    let a := Real.exp (x p.1)
    let b := Real.exp (x p.2.val)
    if i = p.1 then Real.log (crossoverConeShearLowerEigenvalue a b u)
    else if i = p.2.val then Real.log (crossoverConeShearUpperEigenvalue a b u)
    else x i

private theorem log_crossoverConeShearEigenvalueBranch {k : ℕ} (x : V[k]) (p : FlagLowerEntry k)
    (t : ℝ) (i : Fin k) :
    Real.log (crossoverConeShearEigenvalueBranch x p t i) = coneShearLogCurve x p (t ^ 2) i := by
  unfold crossoverConeShearEigenvalueBranch coneShearLogCurve
  split_ifs <;> simp only [Real.log_exp]

private theorem coneShearLogCurve_zero {k : ℕ} {x : V[k]} (hx : StrictMono x) (p : FlagLowerEntry k) :
    coneShearLogCurve x p 0 = x := by
  ext i
  rw [← show (0 : ℝ) ^ 2 = 0 by norm_num, ← log_crossoverConeShearEigenvalueBranch,
    crossoverConeShearEigenvalueBranch_zero hx, Real.log_exp]

private theorem eventually_crossoverConeSortedLogSpectrum_shear {k : ℕ} {x : V[k]}
    (hx : StrictMono x) (p : FlagLowerEntry k) (d : Fin 2) :
    (fun t ↦ crossoverConeSortedLogSpectrum (crossoverConeDiagonalShearGram x p d t)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ coneShearLogCurve x p (t ^ 2)) := by
  filter_upwards [eventually_sorted_log_roots_crossoverConeDiagonalShearGram hx p d] with t ht
  ext i
  unfold crossoverConeSortedLogSpectrum
  rw [ht, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem_ofFn]
  exact log_crossoverConeShearEigenvalueBranch x p t i

private theorem contDiffAt_coneShearLogCurve {k : ℕ} {x : V[k]} (hx : StrictMono x)
    (p : FlagLowerEntry k) : ContDiffAt ℝ 2 (coneShearLogCurve x p) 0 := by
  obtain ⟨hl,hu⟩ := contDiffAt_log_crossoverConeShearEigenvalues_zero
    (Real.exp_pos _) (Real.exp_lt_exp.mpr (hx p.2.property))
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i = p.1
  · simpa only [coneShearLogCurve,hi,ite_true] using hl
  · by_cases hj : i = p.2.val
    · simpa only [coneShearLogCurve,hj,ite_eq_right p.2.property.ne',ite_true] using hu
    · simp only [coneShearLogCurve,ite_eq_right hi,ite_eq_right hj]
      exact contDiffAt_const

private theorem hasDerivAt_coneShearLogCurve {k : ℕ} {x : V[k]} (hx : StrictMono x)
    (p : FlagLowerEntry k) :
    let a := Real.exp (x p.1)
    let b := Real.exp (x p.2.val)
    HasDerivAt (coneShearLogCurve x p)
      ((b / (2 * (a - b))) • (Pi.single p.1 (1 : ℝ) - Pi.single p.2.val (1 : ℝ))) 0 := by
  intro a b
  have hab : a < b := Real.exp_lt_exp.mpr (hx p.2.property)
  obtain ⟨hl,hu⟩ := hasDerivAt_log_crossoverConeShearEigenvalues_zero (Real.exp_pos _) hab
  have hsign : -(b / (2 * (a - b))) = b / (2 * (b - a)) := by
    field_simp [sub_ne_zero.mpr hab.ne,sub_ne_zero.mpr hab.ne']
    ring
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = p.1
  · subst i
    simpa [coneShearLogCurve,Pi.single_eq_of_ne p.2.property.ne, a, b] using hl
  · by_cases hj : i = p.2.val
    · subst i
      simp only [coneShearLogCurve,ite_eq_right hi,ite_true,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
        Pi.single_eq_of_ne hi,Pi.single_eq_same,zero_sub,mul_neg,mul_one]
      rw [hsign]
      exact hu
    · simp only [coneShearLogCurve,ite_eq_right hi,ite_eq_right hj,Pi.smul_apply,Pi.sub_apply,
        Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hj,sub_zero,smul_zero]
      exact hasDerivAt_const 0 (x i)

theorem hasDerivAt_deriv_crossoverConeSortedLogSpectrum_shear_test {k : ℕ} (f : V[k] → ℝ)
    {x : V[k]} (hx : StrictMono x) (hf : ContDiffAt ℝ 2 f x) (p : FlagLowerEntry k) (d : Fin 2) :
    HasDerivAt
      (deriv fun t ↦ f (crossoverConeSortedLogSpectrum (crossoverConeDiagonalShearGram x p d t)))
      (crossoverConeShearSpectralJet x (fun i ↦ deriv (fun t ↦ f (update x i t)) (x i)) p) 0 := by
  let a := Real.exp (x p.1)
  let b := Real.exp (x p.2.val)
  let c := b / (2 * (a - b))
  let g (i : Fin k) := deriv (fun t ↦ f (update x i t)) (x i)
  let Γ := coneShearLogCurve x p
  have hΓ₀ : Γ 0 = x := coneShearLogCurve_zero hx p
  have hΓ := hasDerivAt_coneShearLogCurve hx p
  have hF := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hpartial (i : Fin k) : fderiv ℝ f x (Pi.single i 1) = g i :=
    (hF.comp_hasDerivAt_of_eq (x i) (hasDerivAt_update x i (x i)) (update_eq_self i x).symm).deriv.symm
  have hcomp : HasDerivAt (fun u ↦ f (Γ u)) (c * (g p.1 - g p.2.val)) 0 := by
    have h := hF.comp_hasDerivAt_of_eq 0 hΓ hΓ₀.symm
    change HasDerivAt _ (fderiv ℝ f x (c • (Pi.single p.1 1 - Pi.single p.2.val 1))) 0 at h
    rw [map_smul, map_sub, smul_eq_mul, hpartial, hpartial] at h
    exact h
  have hC : ContDiffAt ℝ 2 (fun u ↦ f (Γ u)) 0 := by
    rw [← hΓ₀] at hf
    exact hf.comp 0 (contDiffAt_coneShearLogCurve hx p)
  have h := hasDerivAt_deriv_comp_sq_zero hcomp hC
  have hjet : 2 * (c * (g p.1 - g p.2.val)) = crossoverConeShearSpectralJet x g p := by
    unfold crossoverConeShearSpectralJet c a b
    field_simp
  rw [hjet] at h
  have hEq :
      (fun t ↦ f (crossoverConeSortedLogSpectrum (crossoverConeDiagonalShearGram x p d t))) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ f (Γ (t ^ 2))) :=
    (eventually_crossoverConeSortedLogSpectrum_shear hx p d).mono fun _ hu ↦ congrArg f hu
  exact h.congr_of_eventuallyEq hEq.deriv

end NHBandPoisson
