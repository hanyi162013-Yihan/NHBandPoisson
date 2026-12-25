module

public import NHBandPoisson.RevisedOpenIntegral
public import NHBandPoisson.MassEnergyScores
public import NHBandPoisson.PathSlotShares

/-! Freezing the denominator in a shrinking spectral disk, including
the disk centered at the origin. -/

@[expose] public noncomputable section

open Finset Metric MeasureTheory
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {δ K r : ℝ} {A : Finset (Fin (n+1))}
  {τ : Fin (n+1) → ℝ} {ε : Fin n → ℝ}

theorem Fiber.Regular.nonneg {f : Fiber n} (hf : f.Regular A δ K τ ε)
    (hA : Interval A) (hδ : 0 < δ) (i : Fin (n+1)) : Nonneg (weightedVar f.S i * f.matrix.det) := by
  have hw (k) : Nonneg (weightedVar f.S k) :=
    (Nonneg.const (hf.rowMass k)).mul (Nonneg.var k)
  have hp (k) : (pathBlocks f.p f.s f.x f.t f.q k).positive := by
    obtain ⟨h₁,h₂,h₃⟩ := hf.shares k
    have ht : 0 ≤ f.t k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact edgeBlock_positive h₁ h₂ h₃ (mul_nonneg hf.radius
      (div_nonneg (mul_nonneg (by norm_num) (hf.center k)) ht))
  have hd (k) (hk : k ∈ A) : (pathBlocks f.p f.s f.x f.t f.q k).dominant (1/16) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf.typical k hk
    exact (edgeBlock_cutoff hδ hf.radius hf.bulk h₁ h₂ h₃ h₄ h₅).1
  exact (hw i).mul (abs_adj_row hw hA hp (by norm_num : (0:ℝ) < 1/16) hd).1

theorem Fiber.Regular.mark_nonneg {f : Fiber n} (hf : f.Regular A δ K τ ε)
    (hA : Interval A) (hδ : 0 < δ) (i : Fin (n+1)) : 0 ≤ f.mark i :=
  functional_nonneg hf.cutoff (hf.nonneg hA hδ i)

theorem disk_denominator {w z : ℂ} (hδ : 0 < δ) (hr : 0 < r) (hw : w ∈ ball z r)
    (hb : δ ≤ 1 - ‖w‖^2) (hz : δ ≤ 1 - ‖z‖^2) :
    |(1 - ‖w‖^2)⁻¹ - (1 - ‖z‖^2)⁻¹| ≤ 2*r/δ^2 := by
  have hd : |‖w‖-‖z‖| ≤ r :=
    (abs_norm_sub_norm_le w z).trans (by simpa [dist_eq_norm] using (mem_ball.mp hw).le)
  have ht : |‖w‖^2-‖z‖^2| ≤ 2*r := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hu : ‖w‖+‖z‖ ≤ 2 := by nlinarith [sq_nonneg (‖w‖-1),sq_nonneg (‖z‖-1)]
    exact mul_le_mul hu hd (abs_nonneg _) (by norm_num)
  have hw' := hδ.trans_le hb
  have hz' := hδ.trans_le hz
  rw [show (1 - ‖w‖^2)⁻¹ - (1 - ‖z‖^2)⁻¹ =
    (‖w‖^2 - ‖z‖^2)/((1-‖w‖^2)*(1-‖z‖^2)) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos hw' hz')]
  refine (div_le_div_of_nonneg_right ht (mul_pos hw' hz').le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [sq]; exact mul_le_mul hb hz hδ.le hw'.le)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem freeze_marked {f : Ω → Fiber n} {z : ℂ} (hδ : 0 < δ) (hr : 0 < r)
    (hz : δ ≤ 1 - ‖z‖^2) (hA : Interval A)
    (hreg : ∀ᵐ ω ∂ν, (f ω).Regular A δ K τ ε)
    (hnear : ∀ᵐ ω ∂ν, ∃ w ∈ ball z r, (f ω).q = ‖w‖^2)
    (ht : Integrable (fun ω ↦ (f ω).markedTarget) ν)
    (h : ∀ i, Integrable (fun ω ↦ (f ω).mark i) ν)
    (hm : ∀ i, (∫ ω, (f ω).mark i ∂ν) ≤ ((n:ℝ)+1)⁻¹) :
    |(∫ ω, (f ω).markedTarget ∂ν) - (∑ i, ∫ ω, (f ω).mark i ∂ν)/(1-‖z‖^2)| ≤
      2*r/δ^2 := by
  have hi := integrable_finsetSum univ (fun i _ ↦ h i)
  have hs : (∫ ω, ∑ i, (f ω).mark i ∂ν) ≤ 1 := by
    rw [integral_finsetSum _ (fun i _ ↦ h i)]
    apply (sum_le_sum (fun i _ ↦ hm i)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity)]
  rw [← integral_finsetSum _ (fun i _ ↦ h i), ← integral_div,
    ← integral_sub ht (hi.div_const _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (ht.sub (hi.div_const _)).abs (hi.const_mul (2*r/δ^2)) ?_).trans ?_)
  · filter_upwards [hreg,hnear] with ω hw hu
    obtain ⟨w,hw',he⟩ := hu
    have hq := hw.bulk
    rw [he] at hq
    have hn : 0 ≤ ∑ i, (f ω).mark i := sum_nonneg fun i _ ↦ hw.mark_nonneg hA hδ i
    change |(f ω).markedTarget - (∑ i, (f ω).mark i)/(1-‖z‖^2)| ≤ _
    rw [Fiber.markedTarget,he,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,
      abs_of_nonneg hn,mul_comm]
    exact mul_le_mul_of_nonneg_right (disk_denominator hδ hr hw' hq hz) hn
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right (by positivity) hs

abbrev Position (n : ℕ) := ℂ × (Fin (n+1) → ℝ) × (Fin (n+1) → ℕ)

/-- Spectral position, block masses and forced counts determine the
local table functional throughout the proof. -/
def physical (W : ℕ) (χ : ℝ → Table (Fin (n+1)) → ℝ) (u : Fin (n+1) → ℝ) (ω : Position n) :
    Fiber n where
  μ := ω.2.1
  S := openPathMassNeighborhood ω.2.1
  p := fun i ↦ openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 0
  s := fun i ↦ openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 2
  x := fun i ↦ openPathMaskedShare (openPathMassLogIncrements ω.2.1) i 1
  a := fun i ↦ W - ω.2.2 i
  W := W
  q := ‖ω.1‖^2
  χ := χ (‖ω.1‖^2)
  u := u

end NHBandPoisson.RevisedOpen
