module

public import NHBandPoisson.RevisedOpenRadius
public import NHBandPoisson.RevisedOpenCutoff
public import NHBandPoisson.RevisedRingFirst

/-! The local row shares suffice for the compensated endpoint estimate.
Interior edges use the signed difference. At the two interfaces of the
active interval a single surviving endpoint is bounded directly. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {μ : Fin (n+1) → ℝ}

theorem center_mass (hμ : ∀ i, 0 < μ i) (i : Fin (n+1)) :
    openPathMaskedShare (openPathMassLogIncrements μ) i 1 = μ i / openPathMassNeighborhood μ i := by
  unfold openPathMaskedShare maskedLocalShare
  rw [sum_maskedShareNumerator_openPath,openPathVertexRatio_eq_massNeighborhood μ hμ]
  simp [maskedShareNumerator,shareNumerator]

theorem right_mass (hμ : ∀ i, 0 < μ i) (e : Fin n) :
    openPathMaskedShare (openPathMassLogIncrements μ) e.castSucc 2 =
      μ e.succ / openPathMassNeighborhood μ e.castSucc := by
  unfold openPathMaskedShare maskedLocalShare
  rw [sum_maskedShareNumerator_openPath,openPathVertexRatio_eq_massNeighborhood μ hμ]
  have h : (2:Fin 3) ∈ openPathSlots e.castSucc := by simp [openPathSlots]
  rw [maskedShareNumerator,ite_eq_left h,openPathIncidentLog_castSucc]
  simp [shareNumerator,openPathMassLogIncrements,Real.exp_sub,Real.exp_log (hμ _),
    div_div_div_cancel_right₀ (hμ e.castSucc).ne']

theorem adjacent_masses (hμ : ∀ i, 0 < μ i) (e : Fin n) :
    μ e.succ ≤ openPathMassNeighborhood μ e.castSucc ∧
    μ e.castSucc ≤ openPathMassNeighborhood μ e.succ := by
  have hr (i : Fin (n+1)) (j : Fin n) : 0 ≤ if j.castSucc=i then μ j.succ else 0 := by
    split <;> first | exact (hμ _).le | exact le_rfl
  have hl (i : Fin (n+1)) (j : Fin n) : 0 ≤ if j.succ=i then μ j.castSucc else 0 := by
    split <;> first | exact (hμ _).le | exact le_rfl
  unfold openPathMassNeighborhood
  have h₁ := single_le_sum (fun j _ ↦ hr e.castSucc j) (mem_univ e)
  have h₂ := single_le_sum (fun j _ ↦ hl e.succ j) (mem_univ e)
  rw [ite_eq_left rfl] at h₁ h₂
  exact ⟨h₁.trans (le_add_of_nonneg_left
    (add_nonneg (hμ _).le (sum_nonneg fun i _ ↦ hl _ i))),
    h₂.trans ((le_add_of_nonneg_left (hμ _).le).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hr _ i)))⟩

theorem own_mass (hμ : ∀ i, 0 < μ i) (i : Fin (n+1)) :
    μ i ≤ openPathMassNeighborhood μ i := by
  apply (le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right ?_) <;>
    apply sum_nonneg <;> intro k _ <;> split <;> first | exact (hμ _).le | exact le_rfl

def edgeScale (A : Finset (Fin (n+1))) (τ : Fin (n+1) → ℝ) (e : Fin n) : ℝ :=
  if e.castSucc ∈ A ∧ e.succ ∈ A then max (τ e.castSucc) (τ e.succ) else 1

variable {A : Finset (Fin (n+1))} {τ : Fin (n+1) → ℝ} {δ : ℝ} {f : Fiber n}

def Typical (f : Fiber n) (A : Finset (Fin (n+1))) (δ : ℝ) (τ : Fin (n+1) → ℝ) : Prop :=
  ∀ i ∈ A, τ i ≤ δ/48 ∧ |f.p i - 1/3| ≤ τ i ∧ |f.s i - 1/3| ≤ τ i ∧
    |f.x i - 1/3| ≤ τ i ∧ |f.t i - (1-f.q)| ≤ τ i

theorem scale_cell (h : Typical f A δ τ) (hδ : δ ≤ 1) (e : Fin n) (s : Bool)
    (hi : (ends A e).site s ∈ A) : τ ((ends A e).site s) ≤ edgeScale A τ e := by
  unfold edgeScale
  split
  · cases s
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact (h _ hi).1.trans (by linarith)

theorem scale_two (h : Typical f A δ τ) (hδ : δ ≤ 1) (e : Fin n) :
    edgeScale A τ e ≤ 2 := by
  unfold edgeScale
  split
  · next he => exact (max_le (h _ he.1).1 (h _ he.2).1).trans (by linarith)
  · norm_num

theorem chosen_active (e : Fin n) {b : Fin (n+1) → ℝ}
    (h : ∃ s, signedWeight A μ b e s ≠ 0) : (ends A e).col ∈ A := by
  by_cases hi : e.castSucc ∈ A
  · simp [ends,hi]
  have hj : e.succ ∈ A := by
    by_contra hn
    obtain ⟨s,hs⟩ := h
    cases s <;> simp [signedWeight, hi,hn] at hs
  simpa [ends,hi] using hj

theorem chosen_scale (h : Typical f A δ τ) (hδ : δ ≤ 1) (e : Fin n)
    (hi : (ends A e).col ∈ A) : τ ((ends A e).col) ≤ edgeScale A τ e := by
  by_cases he : e.castSucc ∈ A
  · simpa [ends,he] using scale_cell h hδ e true he
  · simpa [ends,he] using scale_cell h hδ e false (by simpa [ends,he] using hi)

end NHBandPoisson.RevisedOpen
