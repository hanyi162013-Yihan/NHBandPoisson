module

public import NHBandPoisson.RevisedOpenCancellation

/-! The first signed difference in C.4. Both choices in an augmented
table have nearly the same weight after compensation. Factor the mass of
the first endpoint out of both terms, so no ratio of adjacent masses is
needed in this estimate. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {W δ q τ t b : ℝ}

theorem typical_cell (hW : 0 < W) (hδ : 0 < δ) (hq : 0 ≤ q) (hbulk : δ ≤ 1-q)
    (hτ : τ ≤ δ/48) (hb : |b-W*(1-q)/3| ≤ τ*W) :
    W*δ/4 ≤ b ∧ b ≤ W := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  have h := mul_le_mul_of_nonneg_right hτ hW.le
  have h₁ := mul_le_mul_of_nonneg_left hbulk hW.le
  have h₂ := mul_nonneg hW.le hq
  have hp := mul_pos hW hδ
  constructor <;> linarith only [hp,h,h₁,h₂,hl,hu,hW]

private theorem first_site {p : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (hq : 0 ≤ q) (hbulk : δ ≤ 1-q) (hτ : τ ≤ δ/48)
    (hp : |p-1/3| ≤ τ) (ht : |t-(1-q)| ≤ τ) (hb : |b-W*(1-q)/3| ≤ τ*W) :
    |beta p t * b - W/3| ≤ 10*τ*W/δ := by
  obtain ⟨hl,hu⟩ := typical_cell hW hδ hq hbulk hτ hb
  have hb₀ : 0 ≤ b := le_trans (by positivity) hl
  have ht' : δ/2 ≤ t := by linarith [(abs_le.mp ht).1]
  have ht₀ : 0 < t := by linarith
  have hτ₀ := (abs_nonneg _).trans hp
  have h₁ : |(p-1/3)*b| ≤ τ*W := by
    rw [abs_mul,abs_of_nonneg hb₀]
    exact mul_le_mul hp hu hb₀ hτ₀
  have h₂ : |W*(t-(1-q))| ≤ W*τ := by
    rw [abs_mul,abs_of_pos hW]
    exact mul_le_mul_of_nonneg_left ht hW.le
  have he : |3*p*b-W*t/3| ≤ 5*τ*W := by
    obtain ⟨ha,ha'⟩ := abs_le.mp h₁
    obtain ⟨hc,hc'⟩ := abs_le.mp h₂
    obtain ⟨hd,hd'⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith [mul_nonneg hτ₀ hW.le], by linarith [mul_nonneg hτ₀ hW.le]⟩
  rw [beta, div_mul_eq_mul_div, div_sub' ht₀.ne', abs_div,abs_of_pos ht₀]
  rw [show t*(W/3) = W*t/3 by ring]
  apply (div_le_div_of_nonneg_right he ht₀.le).trans
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) ht').trans_eq (by ring)

private theorem first_magnitude {μ ν S : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : δ ≤ 1-q) (hτ : τ ≤ δ/48)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hS : 0 < S) (hu : μ ≤ S) (hv : ν ≤ S)
    (ht : |t-(1-q)| ≤ τ) (hb : 0 ≤ b) :
    |ν * beta (μ/S) t * b| ≤ 100 / δ^2 * (S*b) := by
  have ht' : δ/2 ≤ t := by linarith [(abs_le.mp ht).1]
  have ht₀ : 0 < t := by linarith
  have hβ : beta (μ/S) t ≤ 100/δ^2 := by
    rw [beta,div_le_div_iff₀ ht₀ (by positivity)]
    have hy := (div_le_one hS).mpr hu
    have hδ' : δ^2 ≤ δ := by nlinarith
    linarith only [hδ',hδ,ht',mul_le_mul_of_nonneg_right hy (sq_nonneg δ)]
  have hβ₀ : 0 ≤ beta (μ/S) t := by unfold beta; positivity
  rw [abs_of_nonneg (by positivity), ← mul_assoc, mul_comm _ S]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hv hβ hβ₀ hS.le) hb

variable {I : Type*} {E : Endpoints I} {B : Table I} {c w : Bool → ℝ}

theorem regular_firstBound {μ ν S R t' : ℝ} (hW : 0 < W) (hδ : 0 < δ) (hq : 0 ≤ q)
    (hbulk : δ ≤ 1-q) (hτ : τ ≤ δ/48)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hS : 0 < S) (hR : 0 < R)
    (hμS : μ ≤ S) (hμR : μ ≤ R) (hνS : ν ≤ S) (hνR : ν ≤ R)
    (hs : |ν/S-1/3| ≤ τ) (hx : |ν/R-1/3| ≤ τ)
    (ht : |t-(1-q)| ≤ τ) (ht' : |t'-(1-q)| ≤ τ)
    (hb : ∀ i, |E.count B i-W*(1-q)/3| ≤ τ*W) (h₂ : ∀ i, 2 ≤ E.count B i)
    (hc : c true = ν * beta (μ/S) t) (hc' : c false = -(μ * beta (ν/R) t'))
    (hw : w true = S) (hw' : w false = R) :
    E.FirstBound B c w (100/δ^2) τ := by
  constructor
  · intro i
    cases i
    · rw [Endpoints.scaled,Endpoints.scaled,hc',hw',neg_mul,abs_neg]
      exact first_magnitude hδ hq hbulk hτ hν hμ hR hνR hμR ht' (E.count_nonneg _ _)
    · rw [Endpoints.scaled,Endpoints.scaled,hc,hw]
      exact first_magnitude hδ hq hbulk hτ hμ hν hS hμS hνS ht (E.count_nonneg _ _)
  · have h₁ := first_site hW hδ hq hbulk hτ hs ht (hb true)
    have h₃ := first_site hW hδ hq hbulk hτ hx ht' (hb false)
    have hl := (typical_cell hW hδ hq hbulk hτ (hb true)).1
    have hτ₀ := (abs_nonneg _).trans hs
    have h₄ : μ * (W*δ/4) ≤ S * E.count B true + R * E.count B false :=
      (mul_le_mul hμS hl (by positivity) hS.le).trans
        (le_add_of_nonneg_right (mul_nonneg hR.le (E.count_nonneg _ _)))
    have he : ν * beta (μ/S) t = μ * beta (ν/S) t := by unfold beta; ring
    simp only [Fintype.sum_bool,Endpoints.scaled,hc,hc',hw,hw',he,neg_mul]
    rw [mul_assoc μ, mul_assoc μ, ← sub_eq_add_neg, ← mul_sub, abs_mul,abs_of_nonneg hμ]
    apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (W/3) _) hμ).trans
    rw [abs_sub_comm (W/3)]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hμ).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 100/δ^2*τ))
    field_simp
    linarith [mul_nonneg hμ hτ₀]
  · exact fun i h ↦ ((h₂ i).not_gt h).elim

theorem firstBound_mono {K K' ε ε' : ℝ} (h : E.FirstBound B c w K ε)
    (hw : ∀ i, 0 ≤ w i) (hK : 0 ≤ K) (hK' : K ≤ K') (he : 0 ≤ ε) (he' : ε ≤ ε') :
    E.FirstBound B c w K' ε' := by
  have hn (i) : 0 ≤ E.scaled w B i := mul_nonneg (hw i) (E.count_nonneg _ _)
  exact ⟨fun i ↦ (h.abs_le i).trans (mul_le_mul_of_nonneg_right hK' (hn i)),
    h.cancellation.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hK' he' he (hK.trans hK')) (sum_nonneg fun i _ ↦ hn i)),h.cells⟩

end NHBandPoisson.RevisedRing
