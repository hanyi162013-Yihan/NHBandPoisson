module

public import NHBandPoisson.PoissonTailDirection

/-! The derivative threshold can depend on the requested tail error.
We use a single parameter B ≥ 1 and charge the exceptional cases to
ordinary first moments with a common coefficient 1/B. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeTailThreshold (B : ℝ) := (probeBlockFactor (B^2) * B^4)⁻¹

theorem probeTailThreshold_pos {B : ℝ} (hB : 0<B) : 0 < probeTailThreshold B := by
  have hd := probeBlockFactor_pos (by positivity : 0 < B^2)
  unfold probeTailThreshold
  positivity

def probeDiscarded (s ω : ℝ) := if (Real.sqrt ω)⁻¹ < s then ω else 0

theorem probeDiscarded_le {s ω : ℝ} (h : 0 ≤ ω) : probeDiscarded s ω ≤ ω := by
  unfold probeDiscarded
  split_ifs <;> first | exact h | exact le_rfl

theorem probeDiscarded_le_sq {s ω : ℝ} (h : 0 ≤ ω) :
    probeDiscarded s ω ≤ s^2 * ω^2 := by
  unfold probeDiscarded
  split_ifs with ht
  · rcases h.eq_or_lt with h|h
    · rw [← h]; positivity
    have hs := Real.sqrt_pos.mpr h
    have h1 : 1 ≤ s*Real.sqrt ω := by
      simpa only [inv_mul_cancel₀ hs.ne'] using mul_le_mul_of_nonneg_right ht.le hs.le
    have h2 : 1 ≤ s^2 * ω := by
      simpa only [mul_pow,Real.sq_sqrt h.le] using one_le_pow₀ h1 (n:=2)
    exact (le_mul_of_one_le_left h.le h2).trans_eq (by ring)
  · positivity

private theorem probeDiscarded_good {B Γ M w q a : ℝ} (hB : 0<B)
    (hΓ : 0<Γ) (hG : Γ ≤ B) (hm : 0≤M) (hw : 0≤w) (ha : 0≤a)
    (hD : w*M ≤ probeBlockFactor (B^2) * Γ)
    (hq : 1 ≤ (B^2)^3*w*q) :
    B * probeDiscarded (probeTailThreshold B * w) (M*a) ≤ Γ * (w*q*a^2) := by
  let D := probeBlockFactor (B^2)
  have hd : 0<D := probeBlockFactor_pos (by positivity)
  calc
    _ ≤ B * ((probeTailThreshold B * w)^2 * (M*a)^2) :=
      mul_le_mul_of_nonneg_left (probeDiscarded_le_sq (mul_nonneg hm ha)) hB.le
    _ = B * (probeTailThreshold B)^2 * (w*M)^2 * a^2 := by ring
    _ ≤ B * (probeTailThreshold B)^2 * (D*Γ)^2 * a^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hD 2) (by positivity)) (sq_nonneg a)
    _ = Γ * a^2 * (Γ / B^7) := by
      change B * ((D * B^4)⁻¹)^2 * (D*Γ)^2 * a^2 = _
      field_simp
    _ ≤ Γ * a^2 * (w*q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity : 0<B^7)]
      exact hG.trans ((le_mul_of_one_le_right hB.le hq).trans_eq (by ring))
    _ = _ := by ring

theorem probeDiscarded_block (hW : 0<W) (hn : W≤n) (k : Fin n)
    {v u : BandVector W n} (hv : ∀ j,0 < blockMass v j) (hu : ∀ j,0 < blockMass u j)
    {B c Γ : ℝ} (hB : 1≤B) (hc : 0≤c) (hΓ : 0<Γ) (hg : 1≤B*Γ) (hG : Γ≤B)
    (he : Γ = ∑ j,probeBlockMark v u c j)
    (ω : Fin W → ℝ) (hw : ∀ i,0≤ω i) (hs : (∑ i,ω i) = probeBlockMark v u c k)
    (ha : ∀ i,ω i = probeBlockMark v u c k * (‖u (k,i)‖^2 / blockMass u k)) :
    B * (∑ i,probeDiscarded (probeTailThreshold B * W) (ω i)) ≤
      Γ * (probeBlockMark v u c k * probeTailCost k v +
        probeBlockMark u v c k * probeTailCost k u +
        W * (probeDirectionScale (blockMass u) k)^2 *
          ∑ i : Fin W, (‖u (k,i)‖^2 / blockMass u k)^2) := by
  have hb : 0<B := by linarith
  have hr := probeTailCost_nonneg k v
  have hl := probeTailCost_nonneg k u
  have hm := probeBlockMark_nonneg v u hc k
  have hm' := probeBlockMark_nonneg u v hc k
  have hsmall : B * (∑ i,probeDiscarded (probeTailThreshold B * W) (ω i))
      ≤ Γ * (probeBlockMark v u c k * B^2) := by
    calc
      _ ≤ B * probeBlockMark v u c k := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun i _ ↦ probeDiscarded_le (s:=probeTailThreshold B * W) (hw i)).trans_eq hs) hb.le
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hg).trans_eq (by ring)
  by_cases hR : probeTailCost k v ≤ B^2
  · by_cases hL : probeTailCost k u ≤ (B^2)^3
    · have hD := probeBlockMark_le hW hn k hv hu (one_le_pow₀ hB) hc hR hL
      rw [← he] at hD
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg hm hr) (mul_nonneg hm' hl))) hΓ.le)
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [ha i]
      exact probeDiscarded_good hb hΓ hG hm (by positivity) (div_nonneg (sq_nonneg _) (hu k).le)
        hD (probeDirectionScale_lower hW k (hu k) hL)
    · refine hsmall.trans (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
        (le_add_of_nonneg_of_le (mul_nonneg hm hr) ?_) (by positivity)) hΓ.le)
      calc
        _ ≤ (B^2)^2 * probeBlockMark u v c k * B^2 := mul_le_mul_of_nonneg_right
          (probeBlockMark_transpose k (hv k) hc hR) (sq_nonneg _)
        _ = probeBlockMark u v c k * (B^2)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hL) hm'
  · exact hsmall.trans (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_not_ge hR) hm)
      (mul_nonneg hm' hl)) (by positivity)) hΓ.le)

end NHBandPoisson

