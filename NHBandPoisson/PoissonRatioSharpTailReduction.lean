module

public import NHBandPoisson.PoissonRatioSharpStatement

/-! Section 4.1. At tilt ±a the two Chernoff exponents for the centered
log ratio agree. Retaining an additive offset in the threshold gives
both a large-deviation bound and a bound for larger overshoots. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

private theorem sharp_ratio_exponential_markov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ} {p τ ε D : ℝ}
    (hi : Integrable (fun X ↦ Real.exp (-p*S X)) μ)
    (hm : (∫ X, Real.exp (-p*S X) ∂μ) ≤ 2 * Real.exp (τ*((p^2-p)/2+ε)+D))
    {E : Set Ω} {u : ℝ} (he : ∀ X ∈ E, u ≤ -p*S X) :
    μ.real E ≤ 2 * Real.exp (τ*((p^2-p)/2+ε)+D-u) := by
  have hs : E ⊆ {X | Real.exp u ≤ Real.exp (-p*S X)} :=
    fun x hx ↦ Real.exp_le_exp.mpr (he x hx)
  refine (measureReal_mono hs).trans ?_
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hi _).trans hm

/-- The constant and the minimum width are independent of a and t. -/
theorem PoissonRatioSharpMGF.tail {δ ε : ℝ} (h : PoissonRatioSharpMGF δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ a ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
      let τ := poissonColumnTime i j z
      (openMatrixLaw W n).real {X | a*τ+t ≤ |openColumnLogRatio i j z X - τ/2|} ≤
        C * Real.exp (-(a^2/2-ε)*τ - a*t) := by
  obtain ⟨D,_,hD⟩ := h ε hε
  refine ⟨4 * Real.exp D, by positivity, ?_⟩
  filter_upwards [hD] with W hW n hn hn' z hz i j a ha t
  intro τ
  let S := openColumnLogRatio i j z
  let L := {X | S X - τ/2 ≤ -(a*τ+t)}
  let R := {X | a*τ+t ≤ S X - τ/2}
  have hE : {X | a*τ+t ≤ |S X - τ/2|} ⊆ L ∪ R := by
    intro X hx
    change a*τ+t ≤ |S X - τ/2| at hx
    rw [abs_eq_max_neg, le_max_iff] at hx
    exact hx.symm.imp_left fun he ↦ (show S X - τ/2 ≤ -(a*τ+t) by linarith)
  have hl := hW n hn hn' z hz i j a (by rw [abs_of_pos ha.1]; exact ha.2)
  have hr := hW n hn hn' z hz i j (-a) (by rw [abs_neg,abs_of_pos ha.1]; exact ha.2)
  have hL := sharp_ratio_exponential_markov hl.1 hl.2.2 (E:=L) (u:= -a*(τ/2-(a*τ+t))) (by
    intro X hx
    change S X - τ/2 ≤ -(a*τ+t) at hx
    exact mul_le_mul_of_nonpos_left (show S X ≤ τ/2-(a*τ+t) by linarith) (neg_nonpos.mpr ha.1.le))
  have hR := sharp_ratio_exponential_markov hr.1 hr.2.2 (E:=R) (u:= a*(τ/2+(a*τ+t))) (by
    intro X hx
    change a*τ+t ≤ S X - τ/2 at hx
    rw [neg_neg]
    exact mul_le_mul_of_nonneg_left (show τ/2+(a*τ+t) ≤ S X by linarith) ha.1.le)
  refine (measureReal_mono hE).trans ((measureReal_union_le L R).trans
    ((add_le_add hL hR).trans_eq ?_))
  rw [mul_assoc (4:ℝ), ← Real.exp_add]
  change 2 * Real.exp (τ*((a^2-a)/2+ε)+D- -a*(τ/2-(a*τ+t))) +
    2 * Real.exp (τ*(((-a)^2- -a)/2+ε)+D-a*(τ/2+(a*τ+t))) = _
  ring_nf

/-- The rescaled distance diverges whenever d/W does, even for a moving
bulk parameter. -/
theorem tendsto_poissonColumnTime_atTop {α : Type*} {l : Filter α}
    {δ : ℝ} (hδ : 0 < δ) {W n : α → ℕ} {z : α → ℂ}
    (i : ∀ k, Site (W k) (n k)) (j : ∀ k, Fin (n k))
    (hz : ∀ᶠ k in l, z k ∈ bulk δ)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(W k)) l atTop) :
    Tendsto (fun k ↦ poissonColumnTime (i k) (j k) (z k)) l atTop := by
  refine tendsto_atTop_mono' l ?_ hd
  filter_upwards [hz] with k hk
  have hw : 0 < W k := Nat.zero_lt_of_lt (i k).2.isLt
  have hs := probeRatioScale_bounds (by positivity : (0:ℝ) < W k) hδ
    (show ‖z k‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hk⟩)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs.1 hs.2.2

theorem PoissonRatioSharpMGF.in_probability {δ : ℝ} (h : PoissonRatioSharpMGF δ)
    (hδ : 0 < δ) {α : Type*} {l : Filter α}
    {W n : α → ℕ} {z : α → ℂ} (i : ∀ k, Site (W k) (n k)) (j : ∀ k, Fin (n k))
    (hW : Tendsto W l atTop) (hn : ∀ᶠ k in l, 2 ≤ n k ∧ n k ≤ (W k)^2)
    (hz : ∀ᶠ k in l, z k ∈ bulk δ)
    (hd : Tendsto (fun k ↦ (openBlockDistance (i k).1 (j k):ℝ)/(W k)) l atTop) :
    ∀ b > 0, Tendsto (fun k ↦ (openMatrixLaw (W k) (n k)).real
      {X | b ≤ |openColumnLogRatio (i k) (j k) (z k) X /
        poissonColumnTime (i k) (j k) (z k) - 1/2|}) l (𝓝 0) := by
  intro b hb
  let a := min b 1
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨lt_min hb zero_lt_one,min_le_right _ _⟩
  have ha₀ := ha.1
  obtain ⟨C,hC,hTail⟩ := h.tail (by positivity : 0<a^2/4)
  let τ (k : α) := poissonColumnTime (i k) (j k) (z k)
  have ht : Tendsto τ l atTop := tendsto_poissonColumnTime_atTop hδ i j hz hd
  have hneg : -(a^2/2-a^2/4) < 0 := by nlinarith [sq_pos_of_pos ha₀]
  have htend := (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg hneg)).const_mul C
  rw [mul_zero] at htend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htend
  filter_upwards [hW.eventually hTail,hn,hz,ht.eventually_gt_atTop 0] with k hk hn' hz' ht'
  have hu := hk (n k) hn'.1 hn'.2 (z k) hz' (i k) (j k) a ha 0
  simp only [mul_zero, sub_zero, add_zero] at hu
  refine (measureReal_mono ?_).trans hu
  intro X hX
  let s := openColumnLogRatio (i k) (j k) (z k) X
  change b ≤ |s/τ k-1/2| at hX
  change a * τ k ≤ |s-τ k/2|
  rw [show s/τ k-1/2 = (s-τ k/2)/τ k by field_simp, abs_div, abs_of_pos ht'] at hX
  exact (le_div_iff₀ ht').mp ((min_le_left b 1).trans hX)

end NHBandPoisson
