module

public import NHBandPoisson.ConditionalEventVariation
public import NHBandPoisson.PoissonBorelWindowCountLimit
public import NHBandPoisson.PoissonBandwidthErrorBounds

/-! Uniform total variation bounds persist under any fixed count
condition that has positive limiting probability. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology

namespace NHBandPoisson

theorem abs_conditionalRatio_sub_le {a b p q e : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 ≤ b) (hbq : b ≤ q) (hNum : |a - b| ≤ e) (hDen : |p - q| ≤ e) :
    |a / p - b / q| ≤ 2 * e / p := by
  have hDiff : a / p - b / q = (a - b) / p + (b / q) * ((q - p) / p) := by
    field_simp
    <;> ring
  have hRatio : 0 ≤ b / q := div_nonneg hb hq.le
  calc
    _ ≤ |a - b| / p + (b / q) * (|p - q| / p) := by
      rw [hDiff]
      simpa only [abs_div, abs_mul, abs_of_pos hp, abs_of_nonneg hRatio, abs_sub_comm q p] using
        abs_add_le ((a - b) / p) (b / q * ((q - p) / p))
    _ ≤ e / p + 1 * (e / p) := add_le_add
      (div_le_div_of_nonneg_right hNum hp.le)
      (mul_le_mul ((div_le_one hq).mpr hbq) (div_le_div_of_nonneg_right hDen hp.le)
        (div_nonneg (abs_nonneg _) hp.le) zero_le_one)
    _ = _ := by ring

theorem tendstoUniformlyOn_conditionedProjectedLaw_of_variation {Z Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (P : ℕ → Z → Measure Ω) (Q : Measure Ω) [IsFiniteMeasure Q] (K : Set Z)
    {E : Set Ω} (hE : MeasurableSet E) (hQ : 0 < Q.real E) {F : Ω → X} (hF : Measurable F)
    (hVar : TendstoUniformlyOn (fun n (p : Z × Set Ω) ↦ (P n p.1).real p.2)
      (fun p ↦ Q.real p.2) atTop (K ×ˢ univ)) :
    (∀ᶠ n in atTop, ∀ z ∈ K, 0 < (P n z).real E) ∧
    TendstoUniformlyOn (fun n (p : Z × Set X) ↦ ((cond (P n p.1) E).map F).real p.2)
      (fun p ↦ ((cond Q E).map F).real p.2) atTop (K ×ˢ univ) := by
  let q := Q.real E
  have hPositive : ∀ᶠ n in atTop, ∀ z ∈ K, q / 2 < (P n z).real E := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hVar (q / 2) (half_pos hQ)] with n hn z hz
    have h := hn (z, E) ⟨hz, mem_univ _⟩
    rw [Real.dist_eq] at h
    have hb := (abs_lt.mp h).2
    change q - (P n z).real E < q / 2 at hb
    linarith only [hb]
  refine ⟨hPositive.mono (fun _ h n hn ↦ (half_pos hQ).trans (h n hn)), ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η := ε * q / 8
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [hPositive, Metric.tendstoUniformlyOn_iff.mp hVar η hη] with n hn hV p hp
  let S := E ∩ F ⁻¹' p.2
  let a := (P n p.1).real S
  let b := Q.real S
  let d := (P n p.1).real E
  have hd : q / 2 < d := hn p.1 hp.1
  have hd₀ : 0 < d := (half_pos hQ).trans hd
  have ha : |a - b| ≤ η := by
    have h := hV (p.1, S) ⟨hp.1, mem_univ _⟩
    change dist b a < η at h
    rw [Real.dist_eq, abs_sub_comm b a] at h
    exact h.le
  have hdq : |d - q| ≤ η := by
    have h := hV (p.1, E) ⟨hp.1, mem_univ _⟩
    change dist q d < η at h
    rw [Real.dist_eq, abs_sub_comm q d] at h
    exact h.le
  have hbq : b ≤ q := measureReal_mono inter_subset_left (measure_ne_top Q _)
  rw [Real.dist_eq, cond_map_real_apply Q hE hF MeasurableSet.of_discrete,
    cond_map_real_apply (P n p.1) hE hF MeasurableSet.of_discrete]
  change |b / q - a / d| < ε
  rw [abs_sub_comm]
  apply (abs_conditionalRatio_sub_le hd₀ hQ measureReal_nonneg hbq ha hdq).trans_lt
  apply (div_lt_iff₀ hd₀).mpr
  have he := mul_lt_mul_of_pos_left hd hε
  dsimp [η]
  nlinarith only [he, mul_pos hε hQ]

universe u

def BulkUniformConditionedBorelCountLimit (M : ∀ W L : ℕ, Measure (BandMatrix W L)) (ν : ℕ → ℂ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (q : ℕ) (B : Fin q → Set ℂ), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
      ∀ C : Set (Fin q → ℕ), 0 < (PlanarPoissonSample.borelWindowCountVectorLaw B).real C →
        ∀ (X : Type u) [MeasurableSpace X] [DiscreteMeasurableSpace X] (F : (Fin q → ℕ) → X),
          let P n z := scaledBandWindowCountVectorLaw (M (W n) (L n))
            (Real.sqrt (((W n * L n : ℕ) : ℝ) * ν (W n) z)) z B
          let Q := PlanarPoissonSample.borelWindowCountVectorLaw B
          (∀ᶠ n in atTop, ∀ z ∈ bulk δ, 0 < (P n z).real C) ∧
            TendstoUniformlyOn (fun n (p : ℂ × Set X) ↦ ((cond (P n p.1) C).map F).real p.2)
              (fun p ↦ ((cond Q C).map F).real p.2) atTop (bulk δ ×ˢ univ)

theorem bulkUniformConditionedBorelCountLimit_of_variation {M : ∀ W L : ℕ, Measure (BandMatrix W L)}
    {ν : ℕ → ℂ → ℝ} (hVar : BulkPoissonBorelWindowCountVariationLimit M ν) :
    BulkUniformConditionedBorelCountLimit.{u} M ν := by
  intro δ hδ hδ' W L hW hL hN hScale q B hB hBb C hPos X _ _ F P Q
  have : IsProbabilityMeasure Q := PlanarPoissonSample.isProbabilityMeasure_borelWindowCountVectorLaw hB
  exact tendstoUniformlyOn_conditionedProjectedLaw_of_variation P Q (bulk δ)
    MeasurableSet.of_discrete hPos Measurable.of_discrete (hVar δ hδ hδ' W L hW hL hN hScale q B hB hBb)

end NHBandPoisson
