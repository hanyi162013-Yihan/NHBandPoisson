module

public import NHBandPoisson.CrossoverConeShearSpectralFactorization
public import Mathlib.Analysis.Matrix.Spectrum

/-! The explicit shear branches are positive and ordered in a
neighborhood of a strictly ordered diagonal spectrum. -/

@[expose] public noncomputable section

open Filter Function Polynomial
open scoped BigOperators Topology

namespace NHBandPoisson

/-- The eigenvalue branches with the original increasing labels retained
at the starting diagonal point. -/
def crossoverConeShearEigenvalueBranch {k : ℕ} (x : Fin k → ℝ) (p : FlagLowerEntry k)
    (t : ℝ) (i : Fin k) : ℝ :=
  let a := Real.exp (x p.1)
  let b := Real.exp (x p.2.val)
  if i = p.1 then crossoverConeShearLowerEigenvalue a b (t ^ 2)
  else if i = p.2.val then crossoverConeShearUpperEigenvalue a b (t ^ 2)
  else Real.exp (x i)

theorem crossoverConeShearEigenvalueBranch_zero {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    (p : FlagLowerEntry k) (i : Fin k) :
    crossoverConeShearEigenvalueBranch x p 0 i = Real.exp (x i) := by
  obtain ⟨hl,hu⟩ := crossoverConeShearEigenvalues_zero (Real.exp_le_exp.mpr (hx p.2.property).le)
  by_cases h₁ : i = p.1
  · subst i
    simpa only [crossoverConeShearEigenvalueBranch,ite_true,zero_pow (by decide : 2 ≠ 0)] using hl
  · by_cases h₂ : i = p.2.val
    · subst i
      simpa only [crossoverConeShearEigenvalueBranch,ite_eq_right h₁,ite_true,
        zero_pow (by decide : 2 ≠ 0)] using hu
    · simp only [crossoverConeShearEigenvalueBranch,ite_eq_right h₁,ite_eq_right h₂]

theorem continuous_crossoverConeShearEigenvalueBranch {k : ℕ} (x : Fin k → ℝ)
    (p : FlagLowerEntry k) (i : Fin k) :
    Continuous (fun t ↦ crossoverConeShearEigenvalueBranch x p t i) := by
  by_cases h₁ : i = p.1
  · simp only [crossoverConeShearEigenvalueBranch,h₁,ite_true,crossoverConeShearLowerEigenvalue,
      crossoverConeShearDiscriminant,crossoverConeShearTrace]
    fun_prop
  · by_cases h₂ : i = p.2.val
    · simp only [crossoverConeShearEigenvalueBranch,h₂,ite_eq_right p.2.property.ne',ite_true,
        crossoverConeShearUpperEigenvalue,crossoverConeShearDiscriminant,crossoverConeShearTrace]
      fun_prop
    · simpa only [crossoverConeShearEigenvalueBranch,ite_eq_right h₁,ite_eq_right h₂] using
        continuous_const (y := Real.exp (x i))

theorem eventually_crossoverConeShearEigenvalueBranch_pos_strictMono {k : ℕ} {x : Fin k → ℝ}
    (hx : StrictMono x) (p : FlagLowerEntry k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, 0 < crossoverConeShearEigenvalueBranch x p t i) ∧
      StrictMono (crossoverConeShearEigenvalueBranch x p t) := by
  let F := crossoverConeShearEigenvalueBranch x p
  have hCont (i : Fin k) : ContinuousAt (fun t ↦ F t i) 0 :=
    (continuous_crossoverConeShearEigenvalueBranch x p i).continuousAt
  have h₀ (i : Fin k) : F 0 i = Real.exp (x i) := crossoverConeShearEigenvalueBranch_zero hx p i
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < F t i := by
    refine Filter.eventually_all.mpr fun i ↦ (hCont i).tendsto.eventually (Ioi_mem_nhds ?_)
    rw [h₀]
    exact Real.exp_pos _
  have hmono : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i < j → F t i < F t j := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases h : i < j
    · have hlt : F 0 i < F 0 j := by rw [h₀,h₀]; exact Real.exp_lt_exp.mpr (hx h)
      exact ((hCont i).eventually_lt (hCont j) hlt).mono fun _ ht _ ↦ ht
    · exact Filter.Eventually.of_forall fun _ ht ↦ (h ht).elim
  exact (hpos.and hmono).mono fun _ h ↦ ⟨h.1,fun i j hij ↦ h.2 i j hij⟩

private theorem prod_coneShearComplement {k : ℕ} (p : FlagLowerEntry k) {M : Type*}
    [CommMonoid M] (F : Fin k → M) :
    (∏ i, F i) = F p.1 * F p.2.val * ∏ i : CrossoverConeShearComplement p, F i.val := by
  let s := (Finset.univ.erase p.1).erase p.2.val
  have hs (i : Fin k) : i ∈ s ↔ i ≠ p.1 ∧ i ≠ p.2.val := by simp [s,and_comm]
  have h₁ : p.1 ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  have h₂ : p.2.val ∈ Finset.univ.erase p.1 := by simp [p.2.property.ne']
  rw [← Finset.prod_subtype s hs F]
  rw [← Finset.prod_erase_mul _ F h₁,← Finset.prod_erase_mul _ F h₂]
  change (∏ i ∈ s, F i) * F p.2.val * F p.1 = _
  ac_rfl

theorem crossoverConeDiagonalShearGram_charpoly_branches {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x)
    (p : FlagLowerEntry k) (d : Fin 2) (t : ℝ) :
    (crossoverConeDiagonalShearGram x p d t).charpoly =
      ∏ i, (X - C (crossoverConeShearEigenvalueBranch x p t i : ℂ)) := by
  rw [crossoverConeDiagonalShearGram_charpoly hx,prod_coneShearComplement p]
  simp only [crossoverConeShearEigenvalueBranch,ite_true,ite_eq_right p.2.property.ne']
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [ite_eq_right i.property.1,ite_eq_right i.property.2]

/-- The ascending logarithmic spectrum agrees locally with the explicit
shear branches. The characteristic roots are counted with multiplicity. -/
theorem eventually_sorted_log_roots_crossoverConeDiagonalShearGram {k : ℕ} {x : Fin k → ℝ}
    (hx : StrictMono x) (p : FlagLowerEntry k) (d : Fin 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      ((crossoverConeDiagonalShearGram x p d t).charpoly.roots.map
        (fun z ↦ Real.log z.re)).sort (· ≤ ·) =
        List.ofFn (fun i ↦ Real.log (crossoverConeShearEigenvalueBranch x p t i)) := by
  filter_upwards [eventually_crossoverConeShearEigenvalueBranch_pos_strictMono hx p] with t ⟨hpos,hmono⟩
  let F := crossoverConeShearEigenvalueBranch x p t
  have hroot : (crossoverConeDiagonalShearGram x p d t).charpoly.roots =
      Finset.univ.val.map (fun i : Fin k ↦ (F i : ℂ)) := by
    rw [crossoverConeDiagonalShearGram_charpoly_branches hx,Polynomial.roots_prod]
    · simp [F]
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [hroot,Multiset.map_map]
  simp only [Function.comp_apply,Complex.ofReal_re,Fin.univ_val_map,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp only [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
  have hm : Monotone (fun i ↦ Real.log (F i)) :=
    fun i _ hij ↦ Real.log_le_log (hpos i) (hmono.monotone hij)
  exact hm.sortedLE_ofFn

end NHBandPoisson
