module

public import NHBandPoisson.RevisedOpenSample
public import NHBandPoisson.ColumnActiveComparison

/-! Apply the integrated comparison to the open Gaussian path.
The remaining input consists of the two separately truncated Kac–Rice
expansions, their local regularity and the marked row cap. -/

@[expose] public noncomputable section

open MeasureTheory Metric Filter
open scoped Topology ENNReal

namespace NHBandPoisson.RevisedOpen

variable {W n L : ℕ} {δ θ F H r : ℝ} {z : ℂ}

/-- A common restricted mass and forced-count measure on the disk.
The two truncation errors are measured separately against the original
Gaussian observables. -/
structure DiskLaw (W n L : ℕ) (z : ℂ) (r δ θ F H : ℝ) where
  ν : Measure (Position n)
  M : ℕ
  R : Fin (n+1) → ℝ
  τ : Fin (n+1) → ℝ
  widths : Widths W M δ (active (n+1) L) τ R
  τ_le : ∀ i, 0 ≤ τ i ∧ τ i ≤ envelope (columnEta W) θ F i
  τ_small : ∀ i ∈ active (n+1) L, τ i ≤ δ/48
  near : ∀ᵐ ω ∂ν, ω.1 ∈ ball z r
  bulk : ∀ᵐ ω ∂ν, δ ≤ 1 - ‖ω.1‖^2
  masses : ∀ᵐ ω ∂ν, ∀ i, 0 < ω.2.1 i
  typical : ∀ᵐ ω ∂ν, Typical (sample W M R ω) (active (n+1) L) δ τ
  plus_int : ∀ i, Integrable (fun ω ↦ (sample W M R ω).markPlus i) ν
  plus_cap : ∀ i, (∫ ω, (sample W M R ω).markPlus i ∂ν) ≤ ((n:ℝ)+1)⁻¹
  spectral_tail :
    |pathColumnMean W (active (n+1) L) z r -
      (∫ ω, (sample W M R ω).spectral (active (n+1) L) ∂ν)| ≤ H * (W:ℝ)⁻¹^5
  marked_tail :
    |(∑ i, ∫ ω, (sample W M R ω).mark i ∂ν) - (columnOpenMarked W (n+1) z).toReal| ≤
      H * (W:ℝ)⁻¹^5

def diskConstant (L : ℕ) (δ F θ H : ℝ) :=
  |errorConstant L δ (10*(100/δ^2)^2) F θ| + H + 2/δ^2 + H/δ

theorem DiskLaw.compare (T : DiskLaw W n L z r δ θ F H)
    (hδ : 0 < δ) (hz : δ ≤ 1-‖z‖^2)
    (hθ : 0 < θ) (hθ' : θ < 1) (hF : 0 ≤ F) (hL : 1 ≤ F*θ^L) (hH : 0 ≤ H)
    (hW : 1 ≤ W) (hl : 1 ≤ Real.log (2*(W:ℝ)))
    (hr : 0 < r) (hr' : r ≤ (W:ℝ)⁻¹^5) :
    |pathColumnMean W (active (n+1) L) z r -
      (columnOpenMarked W (n+1) z).toReal/(1-‖z‖^2)| ≤
        diskConstant L δ F θ H * (columnEta W + ((n:ℝ)+1)⁻¹) := by
  let f := sample W T.M T.R
  let A := active (n+1) L
  let U := ∫ ω, (f ω).spectral A ∂T.ν
  let V := ∫ ω, (f ω).markedTarget ∂T.ν
  let Y := (∑ i, ∫ ω, (f ω).mark i ∂T.ν)/(1-‖z‖^2)
  let E := columnEta W + ((n:ℝ)+1)⁻¹
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  have hreg : ∀ᵐ ω ∂T.ν, (f ω).Regular A δ (100/δ^2) T.τ (edgeScale A T.τ) := by
    filter_upwards [T.masses,T.bulk,T.typical] with ω hμ hb ht
    exact sample_regular T.widths hW hδ hμ hb ht
  have hε := edgeScale_bound hη hθ hθ' hF hL T.τ_le
  have hε' := edgeScale_two (by linarith [sq_nonneg ‖z‖] : δ ≤ 1) T.τ_small
  have hi (i) := mark_integrable T.widths.pos hδ hreg i (measurable_sample_mark i).aestronglyMeasurable
    (T.plus_int i)
  have ht := target_integrable hδ hreg hi
  have hs := spectral_integrable hδ hε' hreg hi T.plus_int
  have hcap (i) : (∫ ω, (f ω).mark i ∂T.ν) ≤ ((n:ℝ)+1)⁻¹ :=
    (integral_mono_ae (hi i) (T.plus_int i)
      (hreg.mono fun _ hω ↦ sample_mark_le_plus T.widths.pos hδ hω i)).trans (T.plus_cap i)
  have hinv : (W:ℝ)⁻¹^5 ≤ E := by
    have hu : (1:ℝ) ≤ W := by exact_mod_cast hW
    exact (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu) (by decide : (5:ℕ) ≠ 0)).trans
      ((columnInv_le_eta hW hl).trans (le_add_of_nonneg_right (by positivity)))
  have h₁ : |pathColumnMean W A z r - U| ≤ H * E :=
    T.spectral_tail.trans (mul_le_mul_of_nonneg_left hinv hH)
  have h₂ : |U - V| ≤ |errorConstant L δ (10*(100/δ^2)^2) F θ| * E :=
    (integrated_comparison hδ hη hθ.le hθ' hF T.τ_le hε hε' hreg hs
      ht hi T.plus_int hcap T.plus_cap).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h₃ : |V - Y| ≤ 2/δ^2 * E := by
    have hn : ∀ᵐ ω ∂T.ν, ∃ w ∈ ball z r, (f ω).q = ‖w‖^2 :=
      T.near.mono fun ω hω ↦ ⟨ω.1,hω,rfl⟩
    refine (freeze_marked hδ hr hz (active_interval _ _) hreg hn ht hi hcap).trans ?_
    rw [mul_comm (2/δ^2), ← mul_div_assoc,mul_comm E]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hr'.trans hinv)
      zero_le_two) (sq_nonneg _)
  have h₄ : |Y - (columnOpenMarked W (n+1) z).toReal/(1-‖z‖^2)| ≤ H/δ * E := by
    unfold Y
    rw [← sub_div,abs_div,abs_of_pos (hδ.trans_le hz),div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (T.marked_tail.trans (mul_le_mul_of_nonneg_left hinv hH))
      (hδ.le.trans hz)).trans (div_le_div_of_nonneg_left (by unfold E; positivity) hδ hz)
  exact (abs_sub_le _ U _).trans ((add_le_add h₁ ((abs_sub_le _ V _).trans
    (add_le_add h₂ ((abs_sub_le _ Y _).trans (add_le_add h₃ h₄))))).trans_eq
      (by unfold diskConstant E; ring))

def OpenColumnTableLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ L : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∃ F ≥ 0, 1 ≤ F*θ^L ∧ ∃ H ≥ 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, W ≤ n+1 → n+1 ≤ W^2 → ∀ z ∈ bulk δ, ∀ᶠ r : ℝ in 𝓝[>] 0,
        Nonempty (DiskLaw W n L z r (δ/2) θ F H)

theorem openActiveColumnComparison (h : OpenColumnTableLaw) : OpenActiveColumnComparison := by
  intro δ hδ hδ'
  obtain ⟨L,θ,hθ,hθ',F,hF,hL,H,hH,hT⟩ := h δ hδ hδ'
  have hd : 0 < δ/2 := by positivity
  refine ⟨diskConstant L (δ/2) F θ H, by unfold diskConstant; positivity, 2*L, ?_⟩
  filter_upwards [hT,eventually_ge_atTop 1,eventually_columnLog] with W hw hW hl n hn hn' z hz
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨active (n+1) L, active_card _ _, ?_⟩
    have hp : 0 < (W:ℝ)⁻¹^5 := by positivity
    filter_upwards [hw n hn hn' z hz,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with r ht hr hr'
    obtain ⟨T⟩ := ht
    have hb : δ/2 ≤ 1-‖z‖^2 := by linarith [show ‖z‖^2 ≤ 1-δ from hz]
    rw [Nat.cast_succ]
    exact T.compare hd hb hθ hθ' hF hL hH hW hl hr (le_of_lt hr')

end NHBandPoisson.RevisedOpen
