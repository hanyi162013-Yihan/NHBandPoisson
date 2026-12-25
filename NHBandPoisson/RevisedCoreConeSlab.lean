module

public import NHBandPoisson.RevisedCoreConeWeight

/-! Pack translated copies of a thin slab into disjoint slabs, separately
for each of the four possible translations. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal ComplexConjugate Function

namespace NHBandPoisson

variable {m W N : ℕ}
local notation "V" => (Fin m → ℂ)

def revisedCoreLevel (i : Fin N) := 1 + (i.val:ℝ)/N

theorem revisedCoreLevel_mem (i : Fin N) : revisedCoreLevel i ∈ Icc (1:ℝ) 2 := by
  have h : (i.val:ℝ) < N := by exact_mod_cast i.isLt
  have h' : (0:ℝ) < N := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  unfold revisedCoreLevel
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(div_lt_one h').mpr h]⟩

theorem revisedCoreLevel_gap (i j : Fin N) (h : i ≠ j) :
    1/(N:ℝ) ≤ |revisedCoreLevel i - revisedCoreLevel j| := by
  have h' : 1 ≤ |(i.val:ℝ) - j.val| := by
    rcases lt_or_gt_of_ne h with h|h
    · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
      linarith [neg_le_abs ((i.val:ℝ)-j.val)]
    · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
      linarith [le_abs_self ((i.val:ℝ)-j.val)]
  rw [revisedCoreLevel,revisedCoreLevel,add_sub_add_left_eq_sub,← sub_div,abs_div,
    show |(N:ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)]
  gcongr

def revisedCoreSlab (a : V) (s : Bool × Bool) (i : Fin N) :=
  {v : V | |(gaussianRowAction a v).re - revisedCoreStep s * revisedCoreLevel i| ≤ 1/(4*N)}

theorem measurable_revisedCoreSlab (a : V) (s : Bool × Bool) (i : Fin N) :
    MeasurableSet (revisedCoreSlab a s i) :=
  measurableSet_le (((Complex.continuous_re.comp (continuous_gaussianRowAction a)).sub
    continuous_const).abs.measurable) measurable_const

theorem revisedCoreSlab_disjoint (a : V) (s : Bool × Bool) :
    Pairwise (Disjoint on (revisedCoreSlab (N:=N) a s)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v h₁ h₂
  let t := (gaussianRowAction a v).re
  have h : 1/(N:ℝ) ≤
      |revisedCoreStep s * revisedCoreLevel i - revisedCoreStep s * revisedCoreLevel j| := by
    rw [← mul_sub,abs_mul]
    exact (revisedCoreLevel_gap i j hij).trans (le_mul_of_one_le_left (abs_nonneg _)
      (revisedCoreStep_bounds s).1)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h' : 1/(4*(N:ℝ)) + 1/(4*N) < 1/N := by field_simp; norm_num
  have h₃ := abs_sub_le (revisedCoreStep s * revisedCoreLevel i) t
    (revisedCoreStep s * revisedCoreLevel j)
  rw [abs_sub_comm _ t] at h₃
  exact h'.not_ge (h.trans (h₃.trans (add_le_add h₁ h₂)))

theorem revisedCore_translated_integrals (a : V) (ha : directionTotal a = 1) (s : Bool × Bool)
    (S : Set V) (hS : MeasurableSet S)
    (hs : ∀ v ∈ S, ‖gaussianRowAction a v‖ ≤ 1/(4*N))
    (f : V → ℝ≥0∞) :
    (∑ i : Fin N, ∫⁻ v in S, f (revisedCoreMove a (revisedCoreStep s * revisedCoreLevel i) v)) ≤
      ∫⁻ v, f v := by
  let T := revisedCoreSlab (N:=N) a s
  have hT : ∀ i, MeasurableSet (T i) := measurable_revisedCoreSlab a s
  have h' (i : Fin N) : (∫⁻ v in S, f (revisedCoreMove a (revisedCoreStep s * revisedCoreLevel i) v)) ≤
      ∫⁻ v in T i, f v := by
    let r := revisedCoreStep s * revisedCoreLevel i
    let z : V := (r:ℂ) • (fun k ↦ conj (a k))
    rw [← lintegral_indicator hS,← lintegral_indicator (hT i),
      ← lintegral_add_right_eq_self (f:=(T i).indicator f) z]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ S
    · have hh : v+z ∈ T i := by
        change |(gaussianRowAction a (revisedCoreMove a r v)).re - r| ≤ _
        rw [revisedCore_action_move_self a ha,Complex.add_re,Complex.ofReal_re,add_sub_cancel_right]
        exact (Complex.abs_re_le_norm _).trans (hs v hv)
      dsimp only
      rw [indicator_of_mem hv,indicator_of_mem hh]
      exact le_rfl
    · rw [indicator_of_notMem hv]
      exact zero_le
  refine (Finset.sum_le_sum (fun i _ ↦ h' i)).trans ?_
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) T :=
    fun _ _ _ _ h ↦ revisedCoreSlab_disjoint a s h
  rw [← lintegral_biUnion_finset hd (fun i _ ↦ hT i)]
  exact setLIntegral_le_lintegral _ _

theorem revisedCore_slab_integral (hm : 4 ≤ m) (hW : W ≤ 2*m) (hN : 0 < N)
    (b : Fin m → ℝ) (hb : ∀ i, b i ∈ Icc (0:ℝ) 3) (a d : V)
    (ha : directionTotal a = 1) (S : Set V) (hS : MeasurableSet S)
    (hv : S ⊆ revisedCoreShell m) (hs : ∀ v ∈ S, ‖gaussianRowAction a v‖ ≤ 1/(4*N)) :
    (N:ℝ≥0∞) * (∫⁻ v in S, revisedCoreWeight W b d v) ≤
      ENNReal.ofReal revisedCoreMoveCost * (4 * ∫⁻ v, revisedCoreWeight W b d v) := by
  let f := revisedCoreWeight W b d
  let g (s : Bool × Bool) (i : Fin N) (v : V) :=
    f (revisedCoreMove a (revisedCoreStep s * revisedCoreLevel i) v)
  have mg (s i) : Measurable (g s i) := (measurable_revisedCoreWeight W b d).comp
    (show Measurable (revisedCoreMove a (revisedCoreStep s * revisedCoreLevel i)) from
      measurable_id.add measurable_const)
  have h (i : Fin N) : (∫⁻ v in S, f v) ≤
      ENNReal.ofReal revisedCoreMoveCost * ∑ s, ∫⁻ v in S, g s i v := by
    rw [← lintegral_finsetSum _ (fun s _ ↦ mg s i),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' hS
    intro v h
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    exact revisedCore_weight_sum hm hW b hb a d v ha (hv h)
      ((hs v h).trans (by gcongr; linarith)) _ (revisedCoreLevel_mem i)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_comm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun s _ ↦
    revisedCore_translated_integrals a ha s S hS hs f
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
    nsmul_eq_mul,show (2:ℕ)*2 = 4 by rfl,Nat.cast_ofNat] using hsum

end NHBandPoisson
