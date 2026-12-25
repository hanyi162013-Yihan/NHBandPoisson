module

public import NHBandPoisson.PoissonStatement
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Section 6.2 of the expanded paper. Write b = √N/W = √h. The exceptional
range b³ ≤ W is exactly h ≤ N^(1/4). On its complement the original
Poisson theorem already applies, even on subsequences of varying widths. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def poissonAspectRoot (W L : ℕ) : ℝ := Real.sqrt ((W*L:ℕ):ℝ)/(W:ℝ)

theorem poissonAspectRoot_pos {W L : ℕ} (hW : 1≤W) (hL : 1≤L) :
    0 < poissonAspectRoot W L := by
  have : 0<W := hW
  have : 0<L := hL
  unfold poissonAspectRoot
  positivity

theorem poissonAspectRoot_sq {W : ℕ} (hW : 1≤W) (L : ℕ) :
    poissonAspectRoot W L ^ 2 = (L:ℝ)/W := by
  have h : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  rw [poissonAspectRoot,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul]
  field_simp

theorem poissonAspectRoot_dimension {W : ℕ} (hW : 1≤W) (L : ℕ) :
    ((W*L:ℕ):ℝ) = (W:ℝ)^2*poissonAspectRoot W L ^ 2 := by
  have h : (0:ℝ)<W := by exact_mod_cast (show 0<W from hW)
  rw [poissonAspectRoot_sq hW,Nat.cast_mul]
  field_simp

theorem poissonAspectRoot_near_iff {W L : ℕ} (hW : 1≤W) (hL : 1≤L) :
    poissonAspectRoot W L ^ 3 ≤ (W:ℝ) ↔
      poissonAspectRoot W L ≤ ((W*L:ℕ):ℝ)^(1/8:ℝ) := by
  let b := poissonAspectRoot W L
  have hb : 0 < b := poissonAspectRoot_pos hW hL
  have hN : (0:ℝ) ≤ ((W*L:ℕ):ℝ) := Nat.cast_nonneg _
  rw [← pow_le_pow_iff_left₀ hb.le (Real.rpow_nonneg hN _) (by decide : (8:ℕ)≠0),
      ← Real.rpow_mul_natCast hN,show (1/8:ℝ)*(↑(8:ℕ):ℝ)=1 by norm_num,Real.rpow_one,
      poissonAspectRoot_dimension hW L]
  change b^3≤(W:ℝ) ↔ b^8≤(W:ℝ)^2*b^2
  rw [show b^8=(b^3)^2*b^2 by ring,mul_le_mul_iff_left₀ (sq_pos_of_pos hb),
      pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg W) (by decide : (2:ℕ)≠0)]

theorem tendsto_poissonAspectRoot {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop := by
  have hg : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n ↦ ?_⟩
    exact div_pos (by exact_mod_cast (show 0<W n from hW n))
      (Real.sqrt_pos_of_pos (by exact_mod_cast Nat.mul_pos (hW n) (hL n)))
  simpa only [Function.comp_def,inv_div,poissonAspectRoot] using tendsto_inv_nhdsGT_zero.comp hg

theorem tendsto_width_of_poissonAspectRoot_near {W L : ℕ→ℕ}
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hNear : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) :
    Tendsto W atTop atTop :=
  tendsto_natCast_atTop_iff (R:=ℝ) |>.mp
    (tendsto_atTop_mono hNear ((tendsto_pow_atTop (by decide : (3:ℕ)≠0)).comp hb))

theorem tendsto_oldPoissonScale_of_far {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hFar : ∀ n,¬poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)) :
    Tendsto (fun n ↦ (W n:ℝ)*Real.log ((W n*L n:ℕ):ℝ)^(3/2:ℝ) /
      Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) := by
  have hNr : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hN
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3/2)
    (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero.comp hNr
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hsmall
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast Nat.mul_pos (hW n) (hL n))) _)) (Real.sqrt_nonneg _)
  · have hfar := (lt_of_not_ge (mt (poissonAspectRoot_near_iff (hW n) (hL n)).mpr (hFar n))).le
    have hn : (1:ℝ)≤((W n*L n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hW n) (hL n)
    dsimp only [Function.comp_apply]
    rw [mul_comm (W n:ℝ),← div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Real.log_nonneg hn) _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _) hfar

end NHBandPoisson
