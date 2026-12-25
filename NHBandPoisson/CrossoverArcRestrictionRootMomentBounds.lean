module

public import NHBandPoisson.CrossoverArcRestrictionSliceVelocity
public import NHBandPoisson.CrossoverArcSimpleRootSum
public import Mathlib.Algebra.Order.Chebyshev

/-! A single-root square moment and a mixed-velocity moment control
the squared trace and its antiholomorphic derivative. -/

@[expose] public noncomputable section

open Matrix Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def crossoverArcRestrictionRootSquareMark (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ : ℂ) (f : ℂ→ℂ) (u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u‖^2)

def crossoverArcRestrictionRootVelocityMark (U V : Finset I) (A : M) (H η : I→ℂ)
    (ε s σ : ℂ) (f : ℂ→ℂ) (u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖crossoverArcRestrictionRootWeight U V A H η ε s σ u*
    star (crossoverArcRestrictionInterpolationVelocity U V A H η ε s σ u)*crossoverWirtingerBar f u‖

theorem crossoverArcSimpleRootSum_eq_finset {p : ℂ[X]} (hp : p.Separable) (F : ℂ→ℝ≥0∞) :
    (∑' u : crossoverArcSimpleRoots p,F u)=∑ u∈p.roots.toFinset,F u := by
  classical
  let e : crossoverArcSimpleRoots p≃p.roots.toFinset :=
    Equiv.subtypeEquivRight (fun u ↦ Set.ext_iff.mp (crossoverArcSimpleRoots_eq_roots _ hp) u)
  calc
    _ = ∑' u : p.roots.toFinset,F u := e.tsum_eq _
    _ = ∑ u : p.roots.toFinset,F u := tsum_fintype _
    _ = _ := Finset.sum_coe_sort _ F

theorem ofReal_sq_norm_crossoverArcRestrictionTrace_le_rootSquareMoment
    (U V : Finset I) (A : M) (H η : I→ℂ) (ε s σ : ℂ) (f : ℂ→ℂ)
    {n : ℕ} (hDegree : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).natDegree≤n)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable) :
    ENNReal.ofReal (‖crossoverArcRestrictionTrace U V A H η ε σ f s‖^2)≤
      (n:ℝ≥0∞)*(∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
        crossoverArcRestrictionRootSquareMark U V A H η ε s σ f u) := by
  unfold crossoverArcRestrictionTrace
  let p := crossoverArcRestrictionPencilPolynomial U V A H η ε s σ
  let S := p.roots.toFinset
  let g : ℂ→ℂ := fun u ↦ crossoverArcRestrictionRootWeight U V A H η ε s σ u*f u
  have hCard : (S.card:ℝ)≤n := by
    exact_mod_cast ((Multiset.toFinset_card_le p.roots).trans (p.card_roots'.trans hDegree))
  have hSq : ‖∑ u∈S,g u‖^2≤(n:ℝ)*∑ u∈S,‖g u‖^2 := calc
    _ ≤ (∑ u∈S,‖g u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (S.card:ℝ)*(∑ u∈S,‖g u‖^2) := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [crossoverArcSimpleRootSum_eq_finset hSep]
  change ENNReal.ofReal (‖∑ u∈S,g u‖^2)≤(n:ℝ≥0∞)*∑ u∈S,ENNReal.ofReal (‖g u‖^2)
  apply (ENNReal.ofReal_le_ofReal hSq).trans_eq
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]

theorem ofReal_norm_crossoverWirtingerBar_crossoverArcRestrictionTrace_le_rootVelocityMoment
    (U V : Finset I) (hVU : V⊆U) (A : M) (H η : I→ℂ) (ε s σ : ℂ) {f : ℂ→ℂ}
    (hf : Differentiable ℝ f)
    (hSep : (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).Separable)
    (hDegree : ∀ᶠ z in 𝓝 (s,σ),
      let p := crossoverArcRestrictionPencilPolynomial U V A H η ε z.1 z.2
      p≠0 ∧ p.natDegree≤(crossoverArcRestrictionPencilPolynomial U V A H η ε s σ).natDegree) :
    ENNReal.ofReal ‖crossoverWirtingerBar (crossoverArcRestrictionTrace U V A H η ε σ f) s‖≤
      ∑' u : crossoverArcSimpleRoots (crossoverArcRestrictionPencilPolynomial U V A H η ε s σ),
        crossoverArcRestrictionRootVelocityMark U V A H η ε s σ f u := by
  rw [crossoverWirtingerBar_crossoverArcRestrictionTrace U V hVU A H η ε s σ hf hSep hDegree,
    crossoverArcSimpleRootSum_eq_finset hSep]
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq
  exact ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)

end NHBandPoisson
