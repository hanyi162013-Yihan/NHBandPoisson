module

public import NHBandPoisson.CrossoverConeShearSpectralTest
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! At a simple positive diagonal spectrum, the coordinate jets of
the Cholesky Gaussian increment give half the radial Laplacian. -/

@[expose] public noncomputable section

open Filter Function Polynomial
open scoped BigOperators Matrix Topology

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k
local notation "E[" k "]" => EuclideanSpace ℝ K[k]
local notation "V[" k "]" => Fin k → ℝ

/-- Apply a Cholesky-coordinate increment at the diagonal point
whose logarithmic eigenvalues are `x`. -/
def crossoverConeDiagonalIncrementGram {k : ℕ} (x : V[k]) (u : K[k] → ℝ) :
    Matrix (Fin k) (Fin k) ℂ :=
  let A := Matrix.diagonal (fun i ↦ (Real.exp (x i / 2) : ℂ))
  let B := A * crossoverCholeskyGaussianIncrement u
  B * Bᴴ

theorem crossoverConeDiagonalIncrementGram_diagonal_axis {k : ℕ} (x : V[k]) (i : Fin k) (t : ℝ) :
    crossoverConeDiagonalIncrementGram x (Pi.single (Sum.inl i : K[k]) t) =
      Matrix.diagonal (fun j ↦ (Real.exp (update x i (x i + t) j) : ℂ)) := by
  unfold crossoverConeDiagonalIncrementGram
  rw [crossoverCholeskyGaussianIncrement_diagonal_axis]
  dsimp only
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same,update_self]
    ring
  · simp only [Pi.single_eq_of_ne h,update_of_ne h,zero_div,add_zero,add_halves]

theorem crossoverConeSortedLogSpectrum_diagonal {k : ℕ} {x : V[k]} (hx : StrictMono x) :
    crossoverConeSortedLogSpectrum (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))) = x := by
  have hroot : (Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun i : Fin k ↦ (Real.exp (x i) : ℂ)) := by
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have hlist :
      ((Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ))).charpoly.roots.map
        (fun z ↦ Real.log z.re)).sort (· ≤ ·) = List.ofFn x := by
    rw [hroot,Multiset.map_map]
    simp only [Function.comp_apply,Complex.ofReal_re,Real.log_exp,Fin.univ_val_map,Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
    exact hx.monotone.sortedLE_ofFn
  ext i
  unfold crossoverConeSortedLogSpectrum
  rw [hlist,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

private theorem eventually_strictMono_update_add {k : ℕ} {x : V[k]} (hx : StrictMono x) (i : Fin k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), StrictMono (update x i (x i + t)) := by
  have hc (j : Fin k) : Continuous (fun t ↦ update x i (x i + t) j) := by
    by_cases hj : j = i
    · subst j
      simp only [update_self]
      fun_prop
    · simp only [update_of_ne hj]
      exact continuous_const
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j l, j < l → update x i (x i + t) j < update x i (x i + t) l := by
    refine Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun l ↦ ?_
    by_cases hjl : j < l
    · have h₀ : update x i (x i + (0 : ℝ)) j < update x i (x i + (0 : ℝ)) l := by
        simpa only [add_zero,update_eq_self] using hx hjl
      have he := (hc j).continuousAt.eventually_lt (hc l).continuousAt h₀
      exact he.mono fun t ht _ ↦ ht
    · exact Filter.Eventually.of_forall fun t ht ↦ (hjl ht).elim
  exact h.mono fun t ht j l hjl ↦ ht j l hjl

private theorem eventually_crossoverConeSortedLogSpectrum_diagonal_axis {k : ℕ} {x : V[k]}
    (hx : StrictMono x) (i : Fin k) :
    (fun t ↦ crossoverConeSortedLogSpectrum
      (crossoverConeDiagonalIncrementGram x (Pi.single (Sum.inl i : K[k]) t))) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ update x i (x i + t)) := by
  filter_upwards [eventually_strictMono_update_add hx i] with t ht
  rw [crossoverConeDiagonalIncrementGram_diagonal_axis,crossoverConeSortedLogSpectrum_diagonal ht]

theorem crossoverCholeskyEulerGenerator_sorted_log_spectral_axes {k : ℕ} (f : V[k] → ℝ)
    {x : V[k]} (hx : StrictMono x) (hf : ContDiffAt ℝ 2 f x) :
    let F (d : K[k]) (t : ℝ) :=
      f (crossoverConeSortedLogSpectrum (crossoverConeDiagonalIncrementGram x (Pi.single d t)))
    let a : E[k] := WithLp.toLp 2 (fun d ↦ deriv (F d) 0)
    let Q := Matrix.diagonal (fun d ↦ deriv (deriv (F d)) 0)
    crossoverCholeskyEulerGenerator k a Q = (1 / 2 : ℝ) * crossoverConeRadialLaplacian f x := by
  intro F a Q
  have hdiag (i : Fin k) : F (.inl i) =ᶠ[𝓝 0] fun t : ℝ ↦ f (update x i (x i + t)) :=
    (eventually_crossoverConeSortedLogSpectrum_diagonal_axis hx i).mono fun _ ht ↦ congrArg f ht
  have hshift (i : Fin k) (t : ℝ) :
      deriv (fun t : ℝ ↦ f (update x i (x i + t))) t = deriv (fun z ↦ f (update x i z)) (x i + t) :=
    deriv_comp_const_add (fun z ↦ f (update x i z)) (x i) t
  apply crossoverCholeskyEulerGenerator_eq_radialLaplacian_of_spectralJet f hx hf
  · intro i
    change deriv (F (.inl i)) 0 = _
    rw [(hdiag i).deriv_eq,hshift,add_zero]
  · intro i
    change Matrix.diagonal (fun d ↦ deriv (deriv (F d)) 0) _ _ = _
    rw [Matrix.diagonal_apply_eq,(hdiag i).deriv.deriv_eq]
    rw [funext (hshift i)]
    rw [deriv_comp_const_add,add_zero]
  · intro p d
    change Matrix.diagonal (fun d ↦ deriv (deriv (F d)) 0) _ _ = _
    rw [Matrix.diagonal_apply_eq]
    exact (hasDerivAt_deriv_crossoverConeSortedLogSpectrum_shear_test f hx hf p d).deriv

end NHBandPoisson
