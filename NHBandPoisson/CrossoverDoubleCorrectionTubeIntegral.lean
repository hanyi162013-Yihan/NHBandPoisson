module

public import NHBandPoisson.CrossoverSameRowTubeIntegral

/-! The two-correction term remains bounded after the random
frozen third factor is integrated. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

set_option maxHeartbeats 13000000 in
theorem exists_lintegral_crossoverDoubleCorrection_on_tube_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} {q W : ℝ} (_hq : 0 ≤ q) (_hBulk : q ≤ 1 - δ) (_hn : 1 ≤ n) (_hW : 0 < W)
        (e f : J[n] → J[n]) (b c : I[k])
        {Ω : Type*} [MeasurableSpace Ω] (θ : Measure Ω) [IsProbabilityMeasure θ]
        (frozen : Ω → A[k,n]) (_hFrozen : Measurable frozen) (u : Ω → J[n] → ℝ)
        (_hu : ∀ i, Measurable (fun p ↦ u p i)) (_hu₁ : ∀ i, Integrable (fun p ↦ u p i) θ)
        {U : ℝ} (_hU : ∀ i, (∫ p, |u p i| ∂θ) ≤ U),
        let K := ginibreCyclicComplexRowCovariance n q W
        let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
        let F (p : Ω × Z[k,n]) := ∑ i, u p.1 i *
          crossoverCoupledShearSiteCorrection K (frozen p.1).2 (frozen p.1).1 (Real.sqrt W) p.2 (e i) b *
          crossoverCoupledShearSiteCorrection K (frozen p.1).2 (frozen p.1).1 (Real.sqrt W) p.2 (f i) c
        (∫⁻ p, if crossoverFrozenShearTransferHeight (frozen p.1) ≤ T
          then ENNReal.ofReal |F p / Real.sqrt W| else 0 ∂θ.prod μ) ≤
          ENNReal.ofReal (C * U / Real.sqrt W) := by
  let H : ℝ := (k : ℝ) * (2 + Real.exp T)
  let D : ℝ := (k : ℝ) * ((k.factorial : ℝ) * (2 + Real.exp T) ^ k * Real.exp (T * k))
  let V : ℝ := (12 / δ ^ 2) ^ 2
  let R : ℝ := V * H / (3 / 2 * (D ^ 2)⁻¹)
  let C := R ^ 2 * (2 * k : ℝ) * ((k : ℝ) * V * H ^ 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr hk) (by positivity [Nat.factorial_pos k])
  have hC : 0 ≤ C := by dsimp [C, V]; positivity
  refine ⟨C, hC, ?_⟩
  intro n q W hq hBulk hn hW e f b c Ω hΩ θ hθ frozen hFrozen u hu hu₁ U hU K μ F
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  let s := Real.sqrt W
  let L : ℝ := n + 1
  let P (p : Ω) := (∑ i, |u p i|) / L
  let G (p : Ω) := (C / s) * P p
  let A := Ω × Z[k,n]
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hg (p : Ω) : 0 ≤ G p := mul_nonneg (div_nonneg hC hs.le)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hL.le)
  have hPI : Integrable P θ := (integrable_finsetSum _ fun i _ ↦ (hu₁ i).abs).div_const _
  have hGI : Integrable G θ := hPI.const_mul _
  have hF : Measurable (fun p : A ↦ F p / s) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro i _
    have hY (i : J[n]) (b : I[k]) := (measurable_crossoverCoupledShearSiteCorrection K s i b).comp
      ((hFrozen.comp measurable_fst).prodMk measurable_snd)
    exact (((hu i).comp measurable_fst).mul (hY (e i) b)).mul (hY (f i) c)
  have hI (p : Ω) : Integrable (fun z ↦ F (p, z) / s) μ := by
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i _
    have hY (j : J[n]) (b : I[k]) :
        MemLp (fun z ↦ crossoverCoupledShearSiteCorrection K (frozen p).2 (frozen p).1 s z j b) 2 μ :=
      memLp_crossoverCoupledShearSiteCorrection K hK _ _ s j b 2 (by norm_num)
    exact ((hY (e i) b).const_mul (u p i)).integrable_mul (hY (f i) c)
  have hPoint (p : Ω) (hp : crossoverFrozenShearTransferHeight (frozen p) ≤ T) :
      (∫ z, |F (p, z) / s| ∂μ) ≤ G p := by
    have hTube := ginibreFrameClosingRowWeight_bounds_on_frozen_tube (frozen p) hp
    have h := integral_abs_crossoverCoupledShearDoubleCorrection_le
      hq hδ hδ' hBulk hk hn hW hH hD (frozen p).2 (frozen p).1 hTube.1 hTube.2 (u p) e f b c
    have hv : (∫ z, |F (p, z)| ∂μ) ≤ C * P p := h
    simp_rw [abs_div, abs_of_pos hs]
    rw [integral_div]
    exact (div_le_div_of_nonneg_right hv hs.le).trans_eq (by unfold G; ring)
  refine (lintegral_frozenTube_abs_le θ μ (crossoverFrozenShearTransferHeight ∘ frozen)
    (fun p ↦ F p / s) G (measurable_crossoverFrozenShearTransferHeight.comp hFrozen)
    hF hg (fun p _ ↦ hI p) hPoint hGI).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hPM : (∫ p, P p ∂θ) ≤ U := by
    unfold P
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ (hu₁ i).abs)]
    calc
      _ ≤ (∑ _ : J[n], U) / L := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hU i) hL.le
      _ = U := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, L]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  unfold G
  rw [integral_const_mul, show C * U / s = C / s * U by ring]
  exact mul_le_mul_of_nonneg_left hPM (div_nonneg hC hs.le)

end NHBandPoisson
