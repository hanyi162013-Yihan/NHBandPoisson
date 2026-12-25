module

public import NHBandPoisson.RevisedOpenDifference
public import NHBandPoisson.RevisedOpenInsertion

/-! The two-edge switch estimate (C.8). The local hypotheses are
bounds for the smooth cutoff, for the first difference of endpoint
weights, and for the active cell counts in an enlarged table.
No hypothesis concerning sums of cofactors is used. -/

@[expose] public noncomputable section

open Finset MvPolynomial Matrix
open NHBandPoisson.ColumnPoly

namespace NHBandPoisson.RevisedOpen.Endpoints

variable {I : Type*} [DecidableEq I] {E F : Endpoints I}
  {c d w v : Bool → ℝ} {χ ψ : Table I → ℝ} {B : Table I} {K ε δ : ℝ}

def count (E : Endpoints I) (B : Table I) (i : Bool) : ℝ := B (E.site i) E.col

def lower (E : Endpoints I) (B : Table I) (i : Bool) := lowerCell (E.site i) E.col B

def scaled (E : Endpoints I) (c : Bool → ℝ) (B : Table I) (i : Bool) : ℝ :=
  c i * E.count B i

def fraction (E F : Endpoints I) (B : Table I) (i j : Bool) : ℝ :=
  if E.count B i < 2 then 1 else E.count (F.lower B j) i / E.count B i

omit [DecidableEq I] in
theorem count_nonneg (E : Endpoints I) (B : Table I) (i : Bool) : 0 ≤ E.count B i :=
  Nat.cast_nonneg _

theorem fraction_bounds (E F : Endpoints I) (B : Table I) (i j : Bool)
    (h : 0 ≤ ε * δ) (hh : 2 ≤ E.count B i → 1 ≤ ε * δ * E.count B i) :
    1/2 ≤ E.fraction F B i j ∧ |E.fraction F B i j - 1| ≤ ε * δ := by
  unfold fraction
  split
  · exact ⟨by norm_num, by simpa using h⟩
  · next hlt =>
    have h₂ := not_lt.mp hlt
    have h₀ : 0 < E.count B i := by linarith
    have h₁ : E.count (F.lower B j) i ≤ E.count B i := by
      unfold count lower lowerCell
      exact_mod_cast Nat.sub_le _ _
    have h₃ : E.count B i ≤ E.count (F.lower B j) i + 1 := by
      unfold count lower lowerCell
      norm_cast
      split <;> omega
    refine ⟨(le_div_iff₀ h₀).mpr (by linarith), ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one h₀).mpr h₁))]
    have he : 1 - ε * δ ≤ E.count (F.lower B j) i / E.count B i :=
      (le_div_iff₀ h₀).mpr (by linarith [hh h₂])
    linarith

theorem transfer_expand (F : Endpoints I) (d : Bool → ℝ) (χ : Table I → ℝ)
    (h : ∀ i, E.count B i < 2 → c i = 0) :
    F.transfer d (E.transfer c χ) B =
      ∑ i, ∑ j, E.scaled c B i * F.scaled d B j *
        (E.fraction F B i j * χ (E.lower (F.lower B j) i)) := by
  unfold transfer compensate
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change d j * (F.count B j * (c i * (E.count (F.lower B j) i * _))) = _
  unfold scaled fraction
  split
  · next h' => simp [h i h']
  · next h' =>
    have hn : E.count B i ≠ 0 := by linarith
    unfold lower
    field_simp

structure FirstBound (E : Endpoints I) (B : Table I) (c w : Bool → ℝ) (K ε : ℝ) : Prop where
  abs_le : ∀ i, |E.scaled c B i| ≤ K * E.scaled w B i
  cancellation : |∑ i, E.scaled c B i| ≤ K * ε * ∑ i, E.scaled w B i
  cells : ∀ i, E.count B i < 2 → c i = 0 ∧ w i = 0

structure CutoffBound (E F : Endpoints I) (B : Table I)
    (χ ψ : Table I → ℝ) (ε δ : ℝ) : Prop where
  center : |χ B| ≤ 1
  first : ∀ i, |χ (E.lower B i) - χ B| ≤ ε
  second : ∀ j, |χ (F.lower B j) - χ B| ≤ δ
  values : ∀ i j, |χ (E.lower (F.lower B j) i)| ≤ 1
  mixed : ∀ i j, |χ (E.lower (F.lower B j) i) - χ (E.lower B i) - χ (F.lower B j) + χ B| ≤ ε*δ
  enlargement : ∀ i j, ψ (E.lower (F.lower B j) i) = 1

theorem transfer_bound (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (he : E.FirstBound B c w K ε) (hf : F.FirstBound B d v K δ)
    (hc : CutoffBound E F B χ ψ ε δ)
    (hcell : ∀ i, 2 ≤ E.count B i → 1 ≤ ε*δ*E.count B i) :
    |F.transfer d (E.transfer c χ) B| ≤
      10*K^2*ε*δ * F.transfer v (E.transfer w ψ) B := by
  rw [transfer_expand F d χ (fun i h ↦ (he.cells i h).1),
    transfer_expand F v ψ (fun i h ↦ (he.cells i h).2)]
  simp only [hc.enlargement,mul_one]
  exact second_difference hε hδ
    (fun i ↦ mul_nonneg (hw i) (E.count_nonneg _ _))
    (fun j ↦ mul_nonneg (hv j) (F.count_nonneg _ _)) he.abs_le hf.abs_le
    he.cancellation hf.cancellation hc.center hc.first hc.second hc.values hc.mixed
    (fun i j ↦ E.fraction_bounds F B i j (mul_nonneg hε hδ) (hcell i))

theorem transfer_nonneg (E : Endpoints I) (hw : ∀ i, 0 ≤ w i)
    (hψ : ∀ B, 0 ≤ ψ B) (B : Table I) : 0 ≤ E.transfer w ψ B :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw i) (mul_nonneg (E.count_nonneg B i) (hψ _))

theorem transfer_bound_on_support (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hψ : ∀ B, 0 ≤ ψ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hc : (∃ i j, χ (E.lower (F.lower B j) i) ≠ 0) →
      E.FirstBound B c w K ε ∧ F.FirstBound B d v K δ ∧ CutoffBound E F B χ ψ ε δ ∧
      ∀ i, 2 ≤ E.count B i → 1 ≤ ε*δ*E.count B i) :
    |F.transfer d (E.transfer c χ) B| ≤
      10*K^2*ε*δ * F.transfer v (E.transfer w ψ) B := by
  by_cases h : ∃ i j, χ (E.lower (F.lower B j) i) ≠ 0
  · obtain ⟨he,hf,ht,hcell⟩ := hc h
    exact transfer_bound hw hv hε hδ he hf ht hcell
  have hz (i j) : χ (E.lower (F.lower B j) i) = 0 := by
    by_contra hn
    exact h ⟨i,j,hn⟩
  have ht : F.transfer d (E.transfer c χ) B = 0 := by
    unfold lower at hz
    simp [transfer, compensate, hz]
  rw [ht,abs_zero]
  exact mul_nonneg (by positivity) (F.transfer_nonneg hv (E.transfer_nonneg hw hψ) B)

end NHBandPoisson.RevisedOpen.Endpoints
