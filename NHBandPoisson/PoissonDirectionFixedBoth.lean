module

public import NHBandPoisson.PoissonDirectionFixed
public import NHBandPoisson.PoissonDirectionRingLongEnergy

/-! Equation (6.5) with common constants for the two graphs and a
minimum path length independent of the bandwidth. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace NHBandPoisson

open DirectionRing

/-- The short end of the allowed range is four blocks on the ring and
a fixed bulk-dependent number of blocks on the open path. -/
theorem direction_column_fixed_exponential {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ c ∈ Ioc (0:ℝ) 1, ∃ b > 0, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, (n:ℝ) ≤ Real.exp (b*W) → ∀ z ∈ bulk δ, ∀ i : Site W n,
      (4 ≤ n → matrixLaw W n {X | ∃ a,
          1-c < periodicColumnEnergy z (revisedCoreColumn X z i) a} ≤
        ENNReal.ofReal (Real.exp (-b*W))) ∧
      (m ≤ n → openMatrixLaw W n {X | ∃ a,
          1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (Real.exp (-b*W))) := by
  obtain ⟨c,hc,b,hb,hR⟩ := direction_ring_max_exponential hδ hδ'
  obtain ⟨m,hm,c',hc',b',hb',hO⟩ := direction_open_fixed_exponential hδ hδ'
  refine ⟨m,hm,min c c',⟨lt_min hc.1 hc'.1,(min_le_left _ _).trans hc.2⟩,
    min b b',lt_min hb hb',?_⟩
  filter_upwards [hR,hO] with W hr ho n hn z hz i
  have hlen {t : ℝ} (ht : min b b' ≤ t) : (n:ℝ) ≤ Real.exp (t*W) :=
    hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg W)))
  have htail {t : ℝ} (ht : min b b' ≤ t) :
      ENNReal.ofReal (Real.exp (-t*W)) ≤ ENNReal.ofReal (Real.exp (-(min b b')*W)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg W)))
  constructor
  · intro hn'
    have h := (hr n hn' (hlen (min_le_left _ _)) z hz i).2
    refine (measure_mono ?_).trans (h.trans (htail (min_le_left _ _)))
    rintro X ⟨a,ha⟩
    exact ⟨a,(sub_le_sub_left (min_le_left c c') 1).trans_lt ha⟩
  · intro hn'
    have h := ho n hn' (hlen (min_le_right _ _)) z hz i
    refine (measure_mono ?_).trans (h.trans (htail (min_le_right _ _)))
    rintro X ⟨a,ha⟩
    exact ⟨a,(sub_le_sub_left (min_le_right c c') 1).trans_lt ha⟩

/-- A single margin works on both graphs, simultaneously for every
fixed polynomial order of the exceptional probability. -/
theorem direction_column_fixed_regularity {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ m : ℕ, 4 ≤ m ∧ ∃ c ∈ Ioc (0:ℝ) 1, ∀ K : ℕ, ∀ᶠ W : ℕ in atTop,
      ∀ n : ℕ, m ≤ n → n ≤ W^2 → ∀ z ∈ bulk δ, ∀ i : Site W n,
      matrixLaw W n {X | ∃ a, 1-c < periodicColumnEnergy z (revisedCoreColumn X z i) a} ≤
        ENNReal.ofReal (1/(W:ℝ)^K) ∧
      openMatrixLaw W n {X | ∃ a, 1-c < directionEnergy z (revisedCoreOpenWindow i a z X)} ≤
        ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨m,_,c,hc,b,hb,h⟩ := direction_column_fixed_exponential hδ hδ'
  refine ⟨max 4 m,le_max_left _ _,c,hc,fun K ↦ ?_⟩
  filter_upwards [h,direction_fixed_power hb K] with W hw hp n hn hn' z hz i
  have hnW : (n:ℝ) ≤ (W:ℝ)^2 := by exact_mod_cast hn'
  obtain ⟨hr,ho⟩ := hw n (hnW.trans hp.1) z hz i
  exact ⟨(hr (max_le_iff.mp hn).1).trans (ENNReal.ofReal_le_ofReal hp.2),
    (ho (max_le_iff.mp hn).2).trans (ENNReal.ofReal_le_ofReal hp.2)⟩

end NHBandPoisson
