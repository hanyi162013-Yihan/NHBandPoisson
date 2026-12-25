module

public import NHBandPoisson.PoissonSparseSwitchWindowLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Equally spaced windows with total unfolded length q*pi/4
realize the pooled Poisson mark law of rate q. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def sparseSwitchWindowSpacing (k : ℕ) : ℝ := (k:ℝ)+1

def equallySpacedSwitchWindowStart (k : ℕ) (i : Fin (k+1)) : ℝ :=
  (i.val:ℝ)*sparseSwitchWindowSpacing k

def equalSparseSwitchWindowLength (q : ℝ≥0) (k : ℕ) : ℝ :=
  ((q:ℝ)*Real.pi/4)/sparseSwitchWindowSpacing k

theorem sparseSwitchWindowSpacing_pos (k : ℕ) : 0 < sparseSwitchWindowSpacing k := by
  unfold sparseSwitchWindowSpacing
  positivity

theorem equalSparseSwitchWindowLength_pos {q : ℝ≥0} (hq : 0 < q) (k : ℕ) :
    0 < equalSparseSwitchWindowLength q k :=
  div_pos (by positivity) (sparseSwitchWindowSpacing_pos k)

theorem dist_equallySpacedSwitchWindowStart_ge {k : ℕ} {i j : Fin (k+1)} (h : i ≠ j) :
    sparseSwitchWindowSpacing k ≤ dist (equallySpacedSwitchWindowStart k i) (equallySpacedSwitchWindowStart k j) := by
  let m := sparseSwitchWindowSpacing k
  have hm := (sparseSwitchWindowSpacing_pos k).le
  have hNat : i.val ≠ j.val := fun e ↦ h (Fin.ext e)
  have hGap : 1 ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne hNat with hi | hj
    · have hle : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      rw [abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-(i.val:ℝ))]
      linarith
    · have hle : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      rw [abs_of_nonneg (by linarith : 0 ≤ (i.val:ℝ)-(j.val:ℝ))]
      linarith
  change m ≤ dist ((i.val:ℝ)*m) ((j.val:ℝ)*m)
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg hm]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hGap hm

set_option maxHeartbeats 13000000 in
theorem tendsto_poissonEquallySpacedSparseSwitchProbability {q : ℝ≥0} (hq : 0 < q) :
    Tendsto (fun k ↦ poissonSparseSwitchProbability (equallySpacedSwitchWindowStart k)
      (fun _ : Fin (k+1) ↦ equalSparseSwitchWindowLength q k)) atTop (𝓝 (aggregateSwitchMarkProbability q)) := by
  let m := sparseSwitchWindowSpacing
  let R := equalSparseSwitchWindowLength q
  let C : ℝ := (q:ℝ)*Real.pi/4
  have hm₁ k : 1 ≤ m k := by dsimp [m,sparseSwitchWindowSpacing]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm k : 0 < m k := sparseSwitchWindowSpacing_pos k
  have hC : 0 < C := by dsimp [C]; positivity
  have hmTop : Tendsto m atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    simp [m,sparseSwitchWindowSpacing]
  have hR₀ : Tendsto R atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hmTop).const_mul C
    change Tendsto (fun k ↦ C/m k) atTop (𝓝 0)
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using h
  have hSmall : ∀ᶠ k in atTop, 4*Real.pi*R k ≤ 1/2 := by
    have h := hR₀.const_mul (4*Real.pi)
    rw [mul_zero] at h
    exact h (Iic_mem_nhds (by norm_num))
  have hGeom : ∀ᶠ k in atTop, 0 ≤ R k ∧ 8*R k ≤ m k ∧
      (∀ i : Fin (k+1), 0 < R k ∧ R k ≤ R k ∧ 4*Real.pi*R k ≤ 1/2) ∧
      ∀ i j : Fin (k+1), i ≠ j → m k ≤ dist (equallySpacedSwitchWindowStart k i) (equallySpacedSwitchWindowStart k j) := by
    filter_upwards [hSmall] with k hk
    have hPos := equalSparseSwitchWindowLength_pos hq k
    have hStep : 4*R k ≤ 4*Real.pi*R k :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hPos.le
    refine ⟨hPos.le,?_ ,fun _ ↦ ⟨hPos,le_rfl,hk⟩,fun _ _ h ↦ dist_equallySpacedSwitchWindowStart_ge h⟩
    linarith [hm₁ k]
  have hSepBound : Tendsto (fun k ↦ m k*Real.exp (-(Real.pi*m k/16))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.pi/16) (by positivity)).comp hmTop
    refine h.congr fun k ↦ ?_
    change m k^(1:ℝ)*Real.exp (-(Real.pi/16)*m k) = _
    rw [Real.rpow_one]
    congr 2
    ring
  have hSep : Tendsto (fun k ↦ (Fintype.card (Fin (k+1)):ℝ)*Real.exp (-(Real.pi*(m k)^2/16)))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ hSepBound
    apply Eventually.of_forall
    intro k
    have hCard : (Fintype.card (Fin (k+1)):ℝ) = m k := by
      simp [m,sparseSwitchWindowSpacing]
    rw [hCard]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hm k).le
    have hSq : m k ≤ (m k)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hm₁ k)) (hm k).le]
    exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq Real.pi_pos.le) (by norm_num))
  have hSum (k : ℕ) (r : ℝ) : (∑ _ : Fin (k+1),r) = m k*r := by
    simp [m,sparseSwitchWindowSpacing,nsmul_eq_mul]
  have hSquare (k : ℕ) : (∑ _ : Fin (k+1),(R k)^2) = C^2*(m k)⁻¹ := by
    rw [hSum]
    change m k*(C/m k)^2 = _
    field_simp [(hm k).ne'] <;> ring
  have hQuad : Tendsto (fun k ↦ ∑ _ : Fin (k+1),(R k)^2) atTop (𝓝 0) := by
    simp_rw [hSquare]
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp hmTop).const_mul (C^2)
  have hLength (k : ℕ) : (∑ _ : Fin (k+1), R k)*(4/Real.pi) = (q:ℝ) := by
    rw [hSum]
    change m k*(C/m k)*(4/Real.pi) = _
    rw [mul_div_cancel₀ _ (hm k).ne']
    simp only [C]
    field_simp [Real.pi_ne_zero]
  exact tendsto_poissonSparseSwitchProbability equallySpacedSwitchWindowStart (fun k _ ↦ R k)
    R m hGeom hSep hQuad q (tendsto_const_nhds.congr fun k ↦ (hLength k).symm)

end NHBandPoisson.PlanarPoissonSample
