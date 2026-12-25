module

public import NHBandPoisson.RevisedOpenProduct

/-! The concrete cutoff for the two-edge switch, valid for any support
relation. The original thresholds are R, the discrete smoothing radius
is M, and the enlarged thresholds include two changes of two cells. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [DecidableEq I] [Fintype I] {P : I → I → Prop} [DecidableRel P]
  {M : ℕ} {m ε δ : ℝ} {R : I → ℝ} {B : Table I} {E F : Endpoints I}

def allowed (P : I → I → Prop) [DecidableRel P] :=
  (univ : Finset (I × I)).filter fun p ↦ P p.1 p.2

def cutoff (P : I → I → Prop) [DecidableRel P] (M : ℕ) (m : ℝ) (R : I → ℝ) :=
  productWindow (allowed P) M m R

def outer (M : ℕ) (R : I → ℝ) (j : I) := R j + 2*M + 4

omit [DecidableEq I] in
theorem cutoff_unit (hM : 0 < M) (B : Table I) :
    0 ≤ cutoff P M m R B ∧ cutoff P M m R B ≤ 1 := product_unit hM

omit [DecidableEq I] in
theorem cutoff_one (hM : 0 < M) (h : ∀ i j, P i j → |(B i j:ℝ)-m| ≤ R j) :
    cutoff P M m R B = 1 := by
  apply prod_eq_one
  intro x hx
  exact window_one hM (h _ _ (mem_filter.mp hx).2)

omit [DecidableEq I] in
theorem cutoff_support (hM : 0 < M) (hb : cutoff P M m R B ≠ 0) (i j : I) (hij : P i j) :
    |(B i j:ℝ)-m| ≤ R j + 2*M := by
  apply window_support hM
  intro hz
  exact hb (prod_eq_zero (i := (i,j)) (mem_filter.mpr ⟨mem_univ _,hij⟩) hz)

omit [Fintype I] in
theorem lower_change (E F : Endpoints I) (B : Table I) (s t : Bool) (i j : I) :
    |(B i j:ℝ) - (E.lower (F.lower B t) s i j:ℝ)| ≤ 2 := by
  have h : E.lower (F.lower B t) s i j ≤ B i j := by
    unfold Endpoints.lower lowerCell
    omega
  have h' : B i j ≤ E.lower (F.lower B t) s i j + 2 := by
    unfold Endpoints.lower lowerCell
    split_ifs <;> omega
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), sub_le_iff_le_add']
  exact_mod_cast h'

theorem cutoff_augmented_tight (hM : 0 < M)
    (hb : ∃ i j, cutoff P M m R (E.lower (F.lower B j) i) ≠ 0)
    (i j : I) (hij : P i j) :
    |(B i j:ℝ)-m| ≤ R j + 2*M + 2 := by
  obtain ⟨s,t,h⟩ := hb
  exact (abs_sub_le _ _ _).trans ((add_le_add (lower_change E F B s t i j)
    (cutoff_support hM h i j hij)).trans_eq (add_comm _ _))

theorem cutoff_augmented (hM : 0 < M)
    (hb : ∃ i j, cutoff P M m R (E.lower (F.lower B j) i) ≠ 0)
    (i j : I) (hij : P i j) :
    |(B i j:ℝ)-m| ≤ outer M R j := by
  unfold outer
  exact (cutoff_augmented_tight hM hb i j hij).trans (by linarith)

theorem cutoff_bounds (hM : 0 < M) (he : E.supported P) (hf : F.supported P)
    (hε : 2/(M:ℝ) ≤ ε) (hδ : 2/(M:ℝ) ≤ δ)
    (hc : 2 ≤ m - outer M R E.col) (hc' : 2 ≤ m - outer M R F.col)
    (hb : ∃ i j, cutoff P M m R (E.lower (F.lower B j) i) ≠ 0) :
    Endpoints.CutoffBound E F B (cutoff P M m R) (sharp P m (outer M R)) ε δ := by
  have hpos : (0:ℝ) < M := by exact_mod_cast hM
  have hsmall : (M:ℝ)⁻¹ ≤ 2/M := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right one_le_two hpos.le
  have hcount (G : Endpoints I) (hg : G.supported P) (h : 2 ≤ m - outer M R G.col)
      (i : Bool) : 2 ≤ cell B (G.site i, G.col) := by
    have hh := (abs_le.mp (cutoff_augmented hM hb _ _ (hg i))).1
    change 2 ≤ B (G.site i) G.col
    exact_mod_cast (by linarith : (2:ℝ) ≤ B (G.site i) G.col)
  have hmem (G : Endpoints I) (hg : G.supported P) (i : Bool) :
      (G.site i,G.col) ∈ allowed P := mem_filter.mpr ⟨mem_univ _, hg i⟩
  refine ⟨product_abs hM,?_,?_,fun _ _ ↦ product_abs hM,?_,?_⟩
  · intro i
    exact (product_diff hM (hmem E he i) (lt_of_lt_of_le (by decide) (hcount E he hc i))).trans
      (hsmall.trans hε)
  · intro i
    exact (product_diff hM (hmem F hf i) (lt_of_lt_of_le (by decide) (hcount F hf hc' i))).trans
      (hsmall.trans hδ)
  · intro i j
    apply (product_mixed hM (hmem E he i) (hmem F hf j) (hcount E he hc i)
      (hcount F hf hc' j)).trans
    apply le_trans _ (mul_le_mul hε hδ (by positivity) ((by positivity : (0:ℝ) ≤ 2/M).trans hε))
    rw [div_mul_div_comm, ← sq (M:ℝ)]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · intro s t
    apply ite_eq_left
    intro i j hij
    have ht := lower_change E F B s t i j
    rw [abs_sub_comm] at ht
    unfold outer
    exact (abs_sub_le _ _ _).trans ((add_le_add ht (cutoff_augmented_tight hM hb i j hij)).trans_eq
      (by ring))

end NHBandPoisson.RevisedOpen
