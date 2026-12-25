module

public import NHBandPoisson.PoissonColumnArcPropagation
public import NHBandPoisson.PoissonColumnArcEval
public import NHBandPoisson.PoissonColumnArcRing
public import NHBandPoisson.PoissonDirectionFixedBoth

/-! Section 6.2, equation (6.9) for every embedded interval.
The interior may cross the cut on a periodic graph and either end
may coincide with the corresponding physical endpoint of a path. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ} {w : ℂ} {ε B : ℝ}


/-- The local propagation bound for one fixed length and distance. -/
def PoissonIntervalBound (W n : ℕ) (hn : 2 ≤ n) (Q : Fin L → Fin L → Prop)
    [DecidableRel Q] (w : ℂ) (l : ℕ) (ε B : ℝ) : Prop :=
  ∀ A : RevisedCoreArc Q n, ∀ k : Fin n,
    (∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n) →
    ∀ i : Site W L, i.1 ∉ poissonArcInterior A → PoissonArcBound A hn k i w ε B

theorem poisson_arc_interval {Q : Fin L → Fin L → Prop} [DecidableRel Q]
    [IsProbabilityMeasure (revisedCoreAmbientLaw W Q)]
    (hw : 0 < W) (hn : 2 ≤ n) (l : ℕ) (hε : 0 < ε) (hB : 1 ≤ B)
    (h₀ : l = 0 → ε = 1)
    (hd : ∀ᵐ X ∂revisedCoreAmbientLaw W Q, (shiftedBandMatrix X w).det ≠ 0)
    (ha : PoissonArcActions (revisedCoreAmbientLaw W Q) Q w ε B)
    (he : ∀ k : Fin n, (∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n) →
      Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
      (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
        B * Real.sqrt W * ε^6) :
    PoissonIntervalBound W n hn Q w l ε B := by
  intro A k hk i hi
  by_cases h : revisedCoreEnd k
  · have hx := hk k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
    unfold revisedCoreEnd at h
    have hε' := h₀ (by omega)
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (by rw [hε']; linarith))
  · refine poisson_arc_propagate A hn k i hi hε (zero_le_one.trans hB) hd ha ?_
    exact poisson_arc_evaluate A hw hn k h w ε B (poisson_arc_end_mean hw hn k (he k hk))

/-- Step 3 on both graphs with a common decay rate. Each failure
probability is bounded by 8 B exp(−3 d l/W), with no polynomial
remainder. The column source can be at either end or anywhere
outside the interior. -/
theorem poisson_equation_6_9 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ B ≥ 1, ∀ᶠ W : ℕ in atTop, ∀ L : ℕ, W ≤ L → L ≤ W^2 →
    ∀ w ∈ bulk δ, ∀ n : ℕ, ∀ hn : 2 ≤ n, n ≤ L → ∀ l : ℕ, l ≤ n →
    let ε := Real.exp (-d*(l:ℝ)/W)
    PoissonIntervalBound W n hn (OpenAdjacent (ℓ:=L)) w l ε B ∧
    PoissonIntervalBound W n hn (Adjacent (ℓ:=L)) w l ε B := by
  obtain ⟨C,hC,r,hr,h⟩ := poisson_equation_6_7_all hδ hδ'
  obtain ⟨m,hm,c,hc,b,hb,h'⟩ := direction_column_fixed_exponential hδ hδ'.le
  let d := min (r/6) (b/3)
  let B := max (max (1:ℝ) C) (3*directionBound c)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : C ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hbc : 3*directionBound c ≤ B := le_max_right _ _
  refine ⟨d,hd,B,hB,?_⟩
  filter_upwards [h,h',eventually_ge_atTop m,eventually_ge_atTop 4,direction_fixed_power hb 1]
    with W hW hW' hmW h4 hp L hL hL' w hz n hn hn' l hl ε
  have hw : 0 < W := by omega
  have hwp : 0 < (W:ℝ) := by positivity
  have hε : 0 < ε := Real.exp_pos _
  have hε' : ε ≤ 2 := le_trans (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _)) hwp.le))
    (by norm_num)
  have h₀ : l = 0 → ε = 1 := by intro hl'; simp [ε,hl']
  have her : Real.exp (-b*W) ≤ ε^3 := revisedCore_exponential_cube hd
    (min_le_right _ _) hwp (by exact_mod_cast (hl.trans (hn'.trans hL')))
  have he (k : Fin n) (hk : ∀ a ∈ revisedCoreBlocks k, l ≤ a.val ∧ a.val+l < n) :
      Integrable (revisedCoreEvaluationNorm hn k w) (openMatrixLaw W n) ∧
      (∫ X, revisedCoreEvaluationNorm hn k w X ∂openMatrixLaw W n) ≤
        B * Real.sqrt W * ε^6 := by
    obtain ⟨hi,he⟩ := hW n hn (hn'.trans hL') w hz k l hk
    refine ⟨hi,he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _)) ?_ (Real.exp_pos _).le
      (mul_nonneg (zero_le_one.trans hB) (Real.sqrt_nonneg _)))⟩
    unfold ε
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hd' : d ≤ r/6 := min_le_left _ _
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) l)]
  have hr' := hW' L ((show (L:ℝ) ≤ (W:ℝ)^2 by exact_mod_cast hL').trans hp.1) w hz
  constructor
  · have ha := poisson_arc_actions_open (L:=L) hw w hc.1 hc.2 hε hε' hB hbc
      (fun i a ↦ by
        refine le_trans (measure_mono ?_) (((hr' i).2 (hmW.trans hL)).trans (ENNReal.ofReal_le_ofReal her))
        exact fun _ ha ↦ ⟨a,ha⟩)
    let _ : IsProbabilityMeasure (revisedCoreAmbientLaw W (OpenAdjacent (ℓ:=L))) :=
      inferInstanceAs (IsProbabilityMeasure (openMatrixLaw W L))
    exact poisson_arc_interval hw hn l hε hB h₀ (ae_open_shiftedBandMatrix_det_ne_zero hw w) ha he
  · have ha := poisson_arc_actions_ring (L:=L) hw (by omega) w hc.1 hc.2 hε hε' hB hbc
      (fun i a ↦ by
        refine le_trans (measure_mono ?_) (((hr' i).1 (by omega)).trans (ENNReal.ofReal_le_ofReal her))
        exact fun _ ha ↦ ⟨a,ha⟩)
    let _ : IsProbabilityMeasure (revisedCoreAmbientLaw W (Adjacent (ℓ:=L))) :=
      inferInstanceAs (IsProbabilityMeasure (matrixLaw W L))
    exact poisson_arc_interval hw hn l hε hB h₀ (ae_ring_shiftedBandMatrix_det_ne_zero hw w) ha he

end NHBandPoisson
