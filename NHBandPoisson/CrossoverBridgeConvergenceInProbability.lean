module

public import NHBandPoisson.CrossoverCompactBridgeExit
public import NHBandPoisson.CrossoverProbabilityEnergyTransfer

/-! Operations on real limits in probability for the varying finite
path spaces, including replacement of a fixed compact logarithm cutoff. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

def CrossoverTendstoInProbability {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) (X : ∀ n,Ω n→ℝ) (a : ℝ) : Prop :=
  ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e < |X n x-a| }) atTop (𝓝 0)

namespace CrossoverTendstoInProbability

variable {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] {μ : ∀ n,Measure (Ω n)}
variable [∀ n,IsFiniteMeasure (μ n)] {X Y : ∀ n,Ω n→ℝ} {a b : ℝ}

theorem add (hX : CrossoverTendstoInProbability μ X a) (hY : CrossoverTendstoInProbability μ Y b) :
    CrossoverTendstoInProbability μ (fun n x ↦ X n x+Y n x) (a+b) := by
  intro e he
  let A n : Set (Ω n) := {x | e/2 < |X n x-a| }
  let B n : Set (Ω n) := {x | e/2 < |Y n x-b| }
  have h := (hX (e/2) (half_pos he)).add (hY (e/2) (half_pos he))
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
  refine Eventually.of_forall fun n ↦ (measureReal_mono (μ:=μ n) ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le (A n) (B n))
  intro x hx
  by_contra hNo
  have hA : |X n x-a|≤e/2 := le_of_not_gt fun h ↦ hNo (Or.inl h)
  have hB : |Y n x-b|≤e/2 := le_of_not_gt fun h ↦ hNo (Or.inr h)
  have hBound := (abs_add_le (X n x-a) (Y n x-b)).trans (add_le_add hA hB)
  rw [show X n x-a+(Y n x-b)=X n x+Y n x-(a+b) by ring,add_halves] at hBound
  exact (not_lt_of_ge hBound) hx

omit [∀ n,IsFiniteMeasure (μ n)] in
theorem neg (hX : CrossoverTendstoInProbability μ X a) :
    CrossoverTendstoInProbability μ (fun n x ↦ -X n x) (-a) := by
  intro e he
  simpa only [neg_sub_neg,abs_sub_comm a] using hX e he

theorem sub (hX : CrossoverTendstoInProbability μ X a) (hY : CrossoverTendstoInProbability μ Y b) :
    CrossoverTendstoInProbability μ (fun n x ↦ X n x-Y n x) (a-b) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

theorem mul_tendsto (hX : CrossoverTendstoInProbability μ X a)
    (f : ℕ→ℝ) (hf : Tendsto f atTop (𝓝 b)) :
    CrossoverTendstoInProbability μ (fun n x ↦ f n*X n x) (b*a) :=
  fun e he ↦ tendsto_measureReal_abs_mul_of_const_tendsto μ X f hf hX he

omit [∀ n,IsFiniteMeasure (μ n)] in
theorem congr (hX : CrossoverTendstoInProbability μ X a) (h : ∀ n x,X n x=Y n x) :
    CrossoverTendstoInProbability μ Y a := by
  intro _ he
  simpa only [h] using hX _ he

theorem congr_off (hX : CrossoverTendstoInProbability μ X a)
    (Bad : ∀ n,Set (Ω n)) (hBad : Tendsto (fun n ↦ (μ n).real (Bad n)) atTop (𝓝 0))
    (hEq : ∀ᶠ n in atTop,∀ x,x∉Bad n → X n x=Y n x) :
    CrossoverTendstoInProbability μ Y a := by
  intro e he
  have h := hBad.add (hX e he)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h
  filter_upwards [hEq] with n hn
  refine (measureReal_mono (μ:=μ n) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro x hx
  rcases em (x∈Bad n) with hb | hb
  · exact Or.inl hb
  · apply Or.inr
    change e < |X n x-a|
    rw [hn x hb]
    exact hx

end CrossoverTendstoInProbability

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem tendsto_measureReal_crossoverCompactBridge_exit_zero
    (k : ℕ) {T ε : ℝ} (hT : 0<T) (hε : 0<ε)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop) :
    Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
      {x | ∃ i, ε≤ginibreAngularStepEnergy (x i)}) atTop (𝓝 0) := by
  have hCrit : ∀ᶠ n in atTop,0<t n ∧ 1≤l n ∧ T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤T+1 := by
    filter_upwards [hl.eventually_ge_atTop 1,hTime.eventually_const_le (show T/2<T by linarith),
      hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hlo hhi
    exact ⟨ht n,hn,hlo,hhi⟩
  have h := tendsto_crossoverCompactBridge_exit_zero k (half_pos hT)
    (show T/2≤T+1 by linarith) hε l t ht₀ hCrit
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

theorem CrossoverTendstoInProbability.compactLog_congr
    (k : ℕ) {T : ℝ} (hT : 0<T)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    {ε₁ ε₂ : ℝ} (hε₁ : 0<ε₁) (hε₂ : 0<ε₂) (ζ₁ ζ₂ : G[k]→M[k])
    (hζ₁ : ∀ u,ginibreAngularStepEnergy u<ε₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hζ₂ : ∀ u,ginibreAngularStepEnergy u<ε₂ → ζ₂ u=ginibreHermitianLogNear u.val)
    (F : ∀ n,(Fin (l n+1)→M[k])→(Fin (l n+1)→G[k])→ℝ) {a : ℝ}
    (h : CrossoverTendstoInProbability (fun n ↦ ginibreSpectralHeatBridge k (t n) (l n))
      (fun n x ↦ F n (ζ₁ ∘ x) x) a) :
    CrossoverTendstoInProbability (fun n ↦ ginibreSpectralHeatBridge k (t n) (l n))
      (fun n x ↦ F n (ζ₂ ∘ x) x) a := by
  let : ∀ n,IsProbabilityMeasure (ginibreSpectralHeatBridge k (t n) (l n)) :=
    fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  let D n : Set (Fin (l n+1)→G[k]) := {x | ∃ i,min ε₁ ε₂≤ginibreAngularStepEnergy (x i)}
  refine h.congr_off D (tendsto_measureReal_crossoverCompactBridge_exit_zero k hT
    (lt_min hε₁ hε₂) l t ht ht₀ hTime hl) (Eventually.of_forall fun n x hx ↦ ?_)
  have hEq : ζ₁ ∘ x=ζ₂ ∘ x := by
    funext i
    have hi : ginibreAngularStepEnergy (x i)<min ε₁ ε₂ := lt_of_not_ge fun h ↦ hx ⟨i,h⟩
    exact (hζ₁ _ (hi.trans_le (min_le_left _ _))).trans (hζ₂ _ (hi.trans_le (min_le_right _ _))).symm
  rw [hEq]

end NHBandPoisson
