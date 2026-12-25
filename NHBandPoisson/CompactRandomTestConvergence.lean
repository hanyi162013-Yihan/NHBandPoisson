module

public import NHBandPoisson.WeakConvergenceVaryingReadout

/-! An observation that vanishes for each fixed test also vanishes
for a tight random test when the observation is uniformly Lipschitz
in the test on events of probability tending to one. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_measureReal_abs_gt_of_tendsto_integral_sq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Ω n → ℝ)
    (hI : ∀ᶠ n in atTop, Integrable (fun x ↦ (F n x)^2) (P n))
    (h : Tendsto (fun n ↦ ∫ x, (F n x)^2 ∂P n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {x | ε < |F n x|}) atTop (𝓝 0) := by
  have hT : Tendsto (fun n ↦ (∫ x, (F n x)^2 ∂P n)/ε^2) atTop (𝓝 0) := by
    simpa only [zero_div] using h.div_const (ε^2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hT
  filter_upwards [hI] with n hn
  have hTail := mul_meas_ge_le_integral_of_nonneg (μ := P n)
    (ae_of_all _ fun x ↦ sq_nonneg (F n x)) hn (ε^2)
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε)).trans hTail
  intro x hx
  change ε^2 ≤ (F n x)^2
  rw [← sq_abs (F n x)]
  exact pow_le_pow_left₀ hε.le (le_of_lt hx) 2

set_option maxHeartbeats 8500000 in
theorem tendsto_measureReal_randomTest_abs_gt_of_compact
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Type*} [MetricSpace E]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Ω n → E → ℝ) (w : ∀ n, Ω n → E)
    (A : ∀ n, Set (Ω n)) {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ n x, x ∈ A n → ∀ s t, |F n x s-F n x t| ≤ B*dist s t)
    (hA : Tendsto (fun n ↦ (P n).real (A n)ᶜ) atTop (𝓝 0))
    (hTight : ∀ η > (0:ℝ), ∃ K : Set E, IsCompact K ∧
      ∀ᶠ n in atTop, (P n).real {x | w n x ∉ K} ≤ η)
    (hTest : ∀ v ε, 0 < ε → Tendsto (fun n ↦ (P n).real {x | ε < |F n x v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {x | ε < |F n x (w n x)|}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ ↦ hb.trans_le measureReal_nonneg
  · intro η hη
    obtain ⟨K,hK,hOut⟩ := hTight (η/4) (by positivity)
    let δ := ε/(2*(B+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨S,hS,hCover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
    let _ : Fintype S := hS.fintype
    let c : ℝ := Fintype.card S
    let ζ := η/(4*(c+1))
    have hζ : 0 < ζ := by dsimp [ζ,c]; positivity
    have hζC : c*ζ ≤ η/4 := by
      unfold ζ
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by dsimp [c]; positivity : 0 < 4*(c+1))).mpr
      have hc : 0 ≤ c := Nat.cast_nonneg _
      nlinarith only [hη,hc]
    have hBδ : B*δ ≤ ε/2 := by
      unfold δ
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2*(B+1))).mpr
      nlinarith only [hε]
    have hFin : ∀ᶠ n in atTop, ∀ v : S, (P n).real {x | ε/2 < |F n x v|} ≤ ζ := by
      rw [eventually_all]
      exact fun v ↦ (hTest v (ε/2) (half_pos hε)).eventually_le_const hζ
    filter_upwards [hOut,hA.eventually_le_const (show 0 < η/4 by positivity),hFin] with n hn hAn hSn
    let U : Set (Ω n) := {x | w n x ∉ K}
    let V (v : S) : Set (Ω n) := {x | ε/2 < |F n x v|}
    have hSub : {x | ε < |F n x (w n x)|} ⊆ (U ∪ (A n)ᶜ) ∪ ⋃ v, V v := by
      intro x hx
      by_contra h
      have hxK : w n x ∈ K := by
        by_contra hk
        exact h (Or.inl (Or.inl hk))
      have hxA : x ∈ A n := by
        by_contra ha
        exact h (Or.inl (Or.inr ha))
      obtain ⟨v,hDist⟩ := mem_iUnion.1 (hCover hxK)
      obtain ⟨hVS,hD⟩ := mem_iUnion.1 hDist
      have hd : dist (w n x) v < δ := Metric.mem_ball.mp hD
      have hL := (hLip n x hxA (w n x) v).trans
        ((mul_le_mul_of_nonneg_left hd.le hB).trans hBδ)
      have hTri := (abs_sub_le (F n x (w n x)) (F n x v) 0)
      simp only [sub_zero] at hTri
      have hb : x ∈ V ⟨v,hVS⟩ := by
        change ε/2 < |F n x v|
        change ε < |F n x (w n x)| at hx
        linarith only [hL,hTri,hx]
      exact h (Or.inr (mem_iUnion.2 ⟨⟨v,hVS⟩,hb⟩))
    have hSum : (∑ v : S, (P n).real (V v)) ≤ η/4 := by
      refine (Finset.sum_le_sum fun v _ ↦ hSn v).trans ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact hζC
    refine ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans_lt ?_
    have h₁ := (measureReal_union_le (μ := P n) U (A n)ᶜ).trans (add_le_add hn hAn)
    have h₂ := (measureReal_iUnion_fintype_le (μ := P n) V).trans hSum
    linarith only [h₁,h₂,hη]


theorem integrable_sq_sub_const_of_integrable_sq_sub_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → ℝ} (hF : Measurable F) {a b : ℝ}
    (hI : Integrable (fun x ↦ (F x-a)^2) P) :
    Integrable (fun x ↦ (F x-b)^2) P := by
  have hJ : Integrable (fun x ↦ 2*(F x-a)^2+2*(a-b)^2) P :=
    (hI.const_mul _).add (integrable_const _)
  refine hJ.mono' (((hF.sub_const b).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith only [sq_nonneg ((F x-a)-(a-b))]

end NHBandPoisson
