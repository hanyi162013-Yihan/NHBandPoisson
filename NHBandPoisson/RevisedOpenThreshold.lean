module

public import NHBandPoisson.RevisedOpenReduction
public import NHBandPoisson.RevisedRingScales

/-! A single choice of smoothing length and geometric boundary layer
works simultaneously for every path length in the comparison. -/

@[expose] public noncomputable section

open Filter
open scoped Topology
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W n L : ℕ} {δ θ T η : ℝ}

def threshold (W : ℕ) (θ T : ℝ) (i : Fin (n+1)) :=
  envelope (columnEta W) θ T i * W

def slack (W : ℕ) (θ T : ℝ) (i : Fin (n+1)) :=
  envelope (columnEta W) θ (T+10) i

def boundaryFactor (θ T : ℝ) (L : ℕ) := T+10+(θ^L)⁻¹

theorem boundaryFactor_large (hθ : 0<θ) (hT : 0≤T) (L : ℕ) :
    1≤boundaryFactor θ T L*θ^L := by
  unfold boundaryFactor
  rw [add_mul,inv_mul_cancel₀ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

theorem slack_bound (hθ : 0<θ) (hT : 0≤T) (L : ℕ) (i : Fin (n+1)) :
    0≤slack W θ T i ∧
    slack W θ T i ≤ envelope (columnEta W) θ (boundaryFactor θ T L) i := by
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  unfold slack envelope boundaryFactor
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

theorem boundary_exists (hδ : 0<δ) (hθ : 0<θ) (hθ' : θ<1) (T : ℝ) :
    ∃ L : ℕ, (T+10)*θ^L ≤ δ/96 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').const_mul (T+10)
  rw [mul_zero] at h
  obtain ⟨L,hL⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ)<δ/96 by positivity))).exists
  exact ⟨L,hL.le⟩

theorem slack_small (h : Large W (δ/4) T (columnEta W)) (hθ : 0<θ) (hθ' : θ<1) (hT : 0≤T)
    (hL : (T+10)*θ^L ≤ δ/96) (i : Fin (n+1)) (hi : i∈active (n+1) L) :
    slack W θ T i ≤ δ/48 := by
  have hd : 0≤δ := by linarith [hL,show 0≤(T+10)*θ^L by positivity]
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hθ.le hθ'.le (Finset.mem_filter.mp hi).2) (show 0≤T+10 by positivity)
  unfold slack envelope
  linarith [h.small]

theorem width_square (h : Large W (δ/4) T η) (hδ : δ≤1) (hT : 0≤T) :
    2 ≤ (windowWidth η:ℝ) ∧ (windowWidth η:ℝ)^2 ≤ W*δ := by
  have hη := h.pos
  have hη' : η ≤ 1 := by nlinarith [h.small]
  have hlo : (2:ℝ) ≤ 2/η := (le_div_iff₀ hη).mpr (by linarith)
  have h₁ : (2:ℝ) ≤ windowWidth η := hlo.trans (Nat.le_ceil _)
  have h₂ : (windowWidth η:ℝ) ≤ 2/η+1 :=
    (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2/η)).le
  have hm : (windowWidth η:ℝ)*η ≤ 3 := by
    have hh := mul_le_mul_of_nonneg_right h₂ hη.le
    rw [add_mul,div_mul_cancel₀ _ hη.ne'] at hh
    linarith
  refine ⟨h₁,le_of_mul_le_mul_right ?_ (sq_pos_of_pos hη)⟩
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hm 2).trans (by linarith only [h.quadratic])

theorem threshold_widths (h : Large W (δ/4) T (columnEta W)) (hδ : δ≤1)
    (hθ : 0<θ) (hT : 0≤T) (A : Finset (Fin (n+1))) :
    Widths W (windowWidth (columnEta W)) δ A (slack W θ T) (threshold W θ T) := by
  have hη := h.pos
  obtain ⟨h₁,h₂⟩ := width_square h hδ hT
  refine ⟨h₁,h₂,by linarith only [h.cells],?_,?_⟩
  · intro i _
    have he := h.enlargement (by linarith) i
    unfold threshold slack envelope outer innerRadius at *
    linarith only [he,show 0≤θ^pathBondDepth i * (W:ℝ) by positivity]
  · intro i _
    refine (windowWidth_bound hη).trans ?_
    unfold slack envelope
    exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left
      (by positivity) (by linarith))

end NHBandPoisson.RevisedOpen
