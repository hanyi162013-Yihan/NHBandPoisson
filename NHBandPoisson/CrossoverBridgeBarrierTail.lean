module

public import NHBandPoisson.CrossoverBridgeExcursionTail
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A Brownian bridge crosses a linearly growing barrier away from
its anchor with exponentially small probability. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem exists_measureReal_crossoverBrownianBridge_barrier_le :
    ∃ c C : ℝ, 0<c ∧ 0≤C ∧ ∀ {T : ℝ}, 0<T → ∀ {b : ℝ}, 0<b → 1≤T*b →
      (crossoverBrownianBridgePathLaw T : Measure P).real
        {f | ∃ u : unitInterval, b≤(u:ℝ) ∧ T*(u:ℝ)/8≤‖f u-f 0‖} ≤
        C*Real.exp (-c*T*b) := by
  obtain ⟨d,D,hd,hD,hTail⟩ := exists_measureReal_crossoverBrownianBridge_interval_norm_ge_le
  let c := d/128
  have hc : 0<c := by unfold c; positivity
  let q := Real.exp (-c)
  have hq₀ : 0<q := Real.exp_pos _
  have hq₁ : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  refine ⟨c,D*(1-q)⁻¹,hc,mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)),?_⟩
  intro T hT b hb hbT
  let μ : Measure P := crossoverBrownianBridgePathLaw T
  let t (n : ℕ) : unitInterval := ⟨min 1 (b+((n:ℝ)+1)/T),⟨
    le_min zero_le_one (add_nonneg hb.le (div_nonneg (by positivity) hT.le)),min_le_left _ _⟩⟩
  have ht (n : ℕ) : (0:unitInterval)<t n := by
    change 0<min (1:ℝ) (b+((n:ℝ)+1)/T)
    exact lt_min zero_lt_one (add_pos_of_pos_of_nonneg hb (div_nonneg (by positivity) hT.le))
  let L (n : ℕ) : P→L[ℝ]P := crossoverRebasedIntervalPath 0 (crossoverAffineTime 0 (t n) (ht n).le)
  let E (n : ℕ) : Set P := {f | (T*b+(n:ℝ))/8≤‖L n f‖}
  let G (n : ℕ) := D*Real.exp (-c*(T*b+(n:ℝ)))
  have hSub : {f : P | ∃ u : unitInterval, b≤(u:ℝ) ∧ T*(u:ℝ)/8≤‖f u-f 0‖} ⊆ ⋃ n,E n := by
    rintro f ⟨u,hu,hFu⟩
    let n := ⌊T*((u:ℝ)-b)⌋₊
    have hLo : (n:ℝ) ≤ T*((u:ℝ)-b) := Nat.floor_le (mul_nonneg hT.le (sub_nonneg.mpr hu))
    have hHi : T*((u:ℝ)-b)<(n:ℝ)+1 := Nat.lt_floor_add_one _
    have huT : (u:ℝ)≤(t n:ℝ) := by
      change (u:ℝ)≤min 1 (b+((n:ℝ)+1)/T)
      apply le_min u.property.2
      have h := (lt_div_iff₀ hT).2 (by simpa only [mul_comm] using hHi)
      linarith
    let v : unitInterval := ⟨(u:ℝ)/(t n:ℝ), div_nonneg u.property.1 (ht n).le,
      (div_le_one (ht n)).2 huT⟩
    have hv : crossoverAffineTime 0 (t n) (ht n).le v=u := by
      apply Subtype.ext
      change ((t n:ℝ)-0)*((u:ℝ)/(t n:ℝ))+0=(u:ℝ)
      rw [sub_zero,add_zero,mul_div_cancel₀ _ (show 0<(t n:ℝ) from ht n).ne']
    have hB : ‖f u-f 0‖≤‖L n f‖ := by
      have h := ContinuousMap.norm_coe_le_norm (L n f) v
      change ‖f (crossoverAffineTime 0 (t n) (ht n).le v)-f 0‖≤‖L n f‖ at h
      rwa [hv] at h
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change (T*b+(n:ℝ))/8≤‖L n f‖
    exact (by linarith : (T*b+(n:ℝ))/8≤T*(u:ℝ)/8).trans (hFu.trans hB)
  have hG₀ (n : ℕ) : 0≤G n := mul_nonneg hD (Real.exp_nonneg _)
  have hE (n : ℕ) : μ.real (E n) ≤ G n := by
    let H := T*b+(n:ℝ)
    have hH : 1≤H := le_trans hbT (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hH₀ : 0<H := by linarith
    have htT : T*(t n:ℝ) ≤ 2*H := by
      have h₀ : (t n:ℝ)≤b+((n:ℝ)+1)/T := min_le_right _ _
      have h := mul_le_mul_of_nonneg_left h₀ hT.le
      rw [mul_add,mul_div_cancel₀ _ hT.ne'] at h
      change 1≤T*b+(n:ℝ) at hH
      dsimp [H]
      linarith
    have hExp : -d*(H/8)^2/(T*(t n:ℝ))≤-c*H := by
      apply (div_le_iff₀ (mul_pos hT (ht n))).2
      have h := mul_le_mul_of_nonneg_left htT (mul_nonneg hc.le hH₀.le)
      dsimp [c] at h ⊢
      nlinarith
    have h := hTail hT 0 (t n) (ht n) (div_nonneg hH₀.le (by norm_num : (0:ℝ)≤8))
    change μ.real (E n) ≤ D*Real.exp (-d*(H/8)^2/(T*((t n:ℝ)-0))) at h
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hD)
  have hEq (n : ℕ) : G n=(D*Real.exp (-c*T*b))*q^n := by
    dsimp [G,q]
    rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hSummable : Summable G := by
    rw [funext hEq]
    exact (summable_geometric_of_lt_one hq₀.le hq₁).mul_left _
  have hSum : (∑' n,G n)=D*(1-q)⁻¹*Real.exp (-c*T*b) := by
    simp only [hEq,tsum_mul_left,tsum_geometric_of_lt_one hq₀.le hq₁]
    ring
  have hM : μ (⋃ n,E n) ≤ ENNReal.ofReal (∑' n,G n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hG₀ hSummable]
    refine (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
    rw [← ofReal_measureReal (measure_ne_top μ (E n))]
    exact ENNReal.ofReal_le_ofReal (hE n)
  refine (measureReal_mono hSub).trans ?_
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hG₀),hSum] at h

end NHBandPoisson
