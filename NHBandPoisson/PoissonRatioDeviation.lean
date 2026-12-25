module

public import NHBandPoisson.PoissonRatioAll

/-! A two-sided probability form of the translated estimate in Section 4.1.
The two signs of the tilt give the lower and upper tails of the same
log mass ratio. The center and the error retain the factor 1/α_q. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson




private theorem poisson_ratio_tail_direction {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ}
    {p τ B : ℝ} (hi : Integrable (fun X ↦ Real.exp (-p*S X)) μ)
    (hm : (∫ X, Real.exp (-p*S X) ∂μ) ≤ 2 * Real.exp (-(τ * probeTiltBracket p - B)))
    {E : Set Ω} {u : ℝ} (he : ∀ X ∈ E, u ≤ -p*S X) :
    μ.real E ≤ 2 * Real.exp (B - τ * probeTiltBracket p - u) := by
  have hs : E ⊆ {X | Real.exp u ≤ Real.exp (-p*S X)} :=
    fun x hx ↦ Real.exp_le_exp.mpr (he x hx)
  refine (measureReal_mono hs).trans ?_
  rw [show B - τ*probeTiltBracket p = -(τ*probeTiltBracket p-B) by ring,
    Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hi _).trans hm

private theorem poisson_ratio_tail_both {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Ω → ℝ}
    {τ B : ℝ} (h : ∀ p : ℝ, |p| ≤ 1 →
      Integrable (fun X ↦ Real.exp (-p*S X)) μ ∧
      (∫ X, Real.exp (-p*S X) ∂μ) ≤ 2 * Real.exp (-(τ * probeTiltBracket p - B)))
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (x : ℝ) :
    μ.real {X | τ/32 + x ≤ |S X - τ/2|} ≤ 4 * Real.exp (B + τ*p^2/2 - p*x) := by
  let L := {X | S X - τ/2 ≤ -(τ/32+x)}
  let R := {X | τ/32+x ≤ S X - τ/2}
  have hs : {X | τ/32 + x ≤ |S X - τ/2|} ⊆ L ∪ R := by
    intro X hx
    change τ/32+x ≤ |S X - τ/2| at hx
    rw [abs_eq_max_neg,le_max_iff] at hx
    exact hx.symm.imp_left fun he ↦ (show S X - τ/2 ≤ -(τ/32+x) by linarith)
  have hl := h p (by rw [abs_of_nonneg hp.1]; exact hp.2)
  have hr := h (-p) (by rw [abs_neg,abs_of_nonneg hp.1]; exact hp.2)
  have hL := poisson_ratio_tail_direction hl.1 hl.2 (E:=L)
    (u:= -p*(τ/2-(τ/32+x))) (by
      intro X hX
      change S X - τ/2 ≤ -(τ/32+x) at hX
      exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hp.1))
  have hR := poisson_ratio_tail_direction hr.1 hr.2 (E:=R)
    (u:= p*(τ/2+(τ/32+x))) (by
      intro X hX
      change τ/32+x ≤ S X - τ/2 at hX
      rw [neg_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hp.1)
  refine (measureReal_mono hs).trans ((measureReal_union_le L R).trans
    ((add_le_add hL hR).trans_eq ?_))
  simp only [probeTiltBracket,abs_neg,abs_of_nonneg hp.1]
  ring_nf

/-- Dimensionless distance d/(W α_q) from the deleted block to the
observed block, with q the squared modulus of the spectral parameter. -/
def poissonColumnTime {W n : ℕ} (i : Site W n) (j : Fin n) (z : ℂ) : ℝ :=
  (openBlockDistance i.1 j:ℝ) / probeRatioScale W (‖z‖^2)

/-- A pointwise two-sided Chernoff bound for the log mass ratio, with
the cubic remainder from Step 3 and no lost numerical factor in p². -/
theorem poisson_ratio_deviation {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ D > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ p ∈ Icc (0:ℝ) 1, ∀ x : ℝ,
      let τ := poissonColumnTime i j z
      let d := (openBlockDistance i.1 j:ℝ)
      (openMatrixLaw W n).real {X | τ/32 + x ≤ |openColumnLogRatio i j z X - τ/2|} ≤
        4 * Real.exp (2*D + D*probeRatioRemainder W*(d/W) + τ*p^2/2 - p*x) := by
  obtain ⟨D,hD,h⟩ := poisson_column_ratio_gain hδ hδ'
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with W hW n hn hn' z hz i j p hp x
  exact poisson_ratio_tail_both (hW n hn hn' z hz i j) hp x

/-- With high probability, S is within (1/32+ε) times the scaled distance
of its central value, up to an additive error with exponential tail.
The prefactor is independent of ε. -/
theorem poisson_section_4_1_tails {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ W^2 →
      ∀ z ∈ bulk δ, ∀ i : Site W n, ∀ j : Fin n, ∀ t : ℝ,
      let τ := poissonColumnTime i j z
      (openMatrixLaw W n).real
        {X | (1/32+ε)*τ+t ≤ |openColumnLogRatio i j z X - τ/2|} ≤
        C * Real.exp (-(ε^2/4)*τ - ε*t) := by
  obtain ⟨D,hD,h⟩ := poisson_ratio_deviation hδ hδ'
  refine ⟨4 * Real.exp (2*D),by positivity,?_⟩
  intro ε he
  have ht := (tendsto_openPathLogCubeCutoff_pow_div_sqrt
    (W:=fun W ↦ (W:ℝ)) tendsto_natCast_atTop_atTop 3).const_mul D
  rw [mul_zero] at ht
  have hr : ∀ᶠ W : ℕ in atTop, D * probeRatioRemainder W ≤ ε^2/4 :=
    ht.eventually (ge_mem_nhds (by have := he.1; positivity : (0:ℝ) < ε^2/4))
  filter_upwards [hr,h,eventually_gt_atTop 0] with W hw hW hW' n hn hn' z hz i j t
  intro τ
  have hs := probeRatioScale_bounds (by positivity : (0:ℝ) < W) hδ
    (show ‖z‖^2 ∈ Icc (0:ℝ) (1-δ) from ⟨sq_nonneg _,hz⟩)
  have hl : (openBlockDistance i.1 j:ℝ)/W ≤ τ :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs.1 hs.2.2
  have hb := (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (openBlockDistance i.1 j:ℝ)/W by positivity)).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [show (1/32+ε)*τ+t = τ/32+(ε*τ+t) by ring]
  refine (hW n hn hn' z hz i j ε ⟨he.1.le,he.2⟩ (ε*τ+t)).trans ?_
  rw [mul_assoc (4:ℝ),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  change 2*D + D*probeRatioRemainder W*((openBlockDistance i.1 j:ℝ)/W) +
    τ*ε^2/2 - ε*(ε*τ+t) ≤ _
  linarith only [hb]

end NHBandPoisson

