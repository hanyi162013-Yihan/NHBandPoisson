module

public import NHBandPoisson.CrossoverHigherRowTubeIntegral
public import NHBandPoisson.CrossoverFrozenTubeIntegration

/-! The third factor in the two-incidence case may depend on the frozen
data. Its second moment controls the integrated single-correction term. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexOrder Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

set_option maxHeartbeats 13500000 in
theorem exists_lintegral_crossoverSameRowCorrection_on_tube_le
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n : ℕ} {q W : ℝ} (_hq : 0 ≤ q) (_hBulk : q ≤ 1 - δ) (_hn : 1 ≤ n) (_hW : 0 < W)
        (e : J[n] → J[n]) (f : Equiv.Perm J[n]) (b c : I[k])
        {Ω : Type*} [MeasurableSpace Ω] (θ : Measure Ω) [IsProbabilityMeasure θ]
        (frozen : Ω → A[k,n]) (_hFrozen : Measurable frozen) (u : Ω → J[n] → ℝ)
        (_hu : ∀ i, Measurable (fun p ↦ u p i)) (_hu₂ : ∀ i, MemLp (fun p ↦ u p i) 2 θ)
        {U : ℝ} (_hU : ∀ i, (∫ p, (u p i) ^ 2 ∂θ) ≤ U),
        let K := ginibreCyclicComplexRowCovariance n q W
        let μ := gaussianProperComplex (ginibreFrameReindexedRowCovariance (k := k) K)
        let F (p : Ω × Z[k,n]) := ∑ i, u p.1 i *
          crossoverCoupledShearSiteCorrection K (frozen p.1).2 (frozen p.1).1 (Real.sqrt W) p.2 (e i) b *
          (Real.sqrt W * crossoverUnrestrictedShearComponents p.2 c (f i))
        (∫⁻ p, if crossoverFrozenShearTransferHeight (frozen p.1) ≤ T
          then ENNReal.ofReal |F p / Real.sqrt W| else 0 ∂θ.prod μ) ≤
          ENNReal.ofReal (C * (1 + U) / Real.sqrt W) := by
  let H : ℝ := (k : ℝ) * (2 + Real.exp T)
  let D : ℝ := (k : ℝ) * ((k.factorial : ℝ) * (2 + Real.exp T) ^ k * Real.exp (T * k))
  let V : ℝ := (12 / δ ^ 2) ^ 2
  let R : ℝ := V * H / (3 / 2 * (D ^ 2)⁻¹)
  let C₁ := (k : ℝ) * V * H ^ 2
  let C₂ := (2 * k : ℝ) * (V / 2 * R ^ 2)
  let C := (C₁ + C₂) / 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos (Nat.cast_pos.mpr hk) (by positivity [Nat.factorial_pos k])
  have h₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have h₂ : 0 ≤ C₂ := by dsimp [C₂, V]; positivity
  have hC : 0 ≤ C := div_nonneg (add_nonneg h₁ h₂) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro n q W hq hBulk hn hW e f b c Ω hΩ θ hθ frozen hFrozen u hu hu₂ U hU K μ F
  let _ : IsProbabilityMeasure μ := by unfold μ gaussianProperComplex; infer_instance
  let s := Real.sqrt W
  let L : ℝ := n + 1
  let P (p : Ω) := (∑ i, (u p i) ^ 2) / L
  let G (p : Ω) := (C / s) * (1 + P p)
  let X (i : J[n]) (z : Z[k,n]) := s * crossoverUnrestrictedShearComponents z c (f i)
  let A := Ω × Z[k,n]
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
  have hP (p : Ω) : 0 ≤ P p := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hL.le
  have hg (p : Ω) : 0 ≤ G p :=
    mul_nonneg (div_nonneg hC hs.le) (add_nonneg zero_le_one (hP p))
  have hUi (i : J[n]) : Integrable (fun p ↦ (u p i) ^ 2) θ :=
    (memLp_two_iff_integrable_sq (hu₂ i).aestronglyMeasurable).mp (hu₂ i)
  have hPI : Integrable P θ := (integrable_finsetSum _ fun i _ ↦ hUi i).div_const _
  have hGI : Integrable G θ := ((integrable_const 1).add hPI).const_mul _
  have hXmeas (i : J[n]) : Measurable (X i) :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : J[n] ↦ ℝ) (f i)).continuous.measurable.comp
      ((measurable_pi_apply c).comp (continuous_crossoverUnrestrictedShearComponents k n).measurable))).const_mul _
  have hF : Measurable (fun p : A ↦ F p / s) := by
    apply Measurable.div_const _ _
    apply Finset.measurable_sum
    intro i _
    have hY := (measurable_crossoverCoupledShearSiteCorrection K s (e i) b).comp
      ((hFrozen.comp measurable_fst).prodMk measurable_snd)
    exact (((hu i).comp measurable_fst).mul hY).mul ((hXmeas i).comp measurable_snd)
  have hI (p : Ω) : Integrable (fun z ↦ F (p, z) / s) μ := by
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i _
    have hF₂ : MemLp (X i) 2 μ := memLp_standardized_crossoverUnrestrictedShearComponent q W c (f i)
    have hY : MemLp (fun z ↦ crossoverCoupledShearSiteCorrection K (frozen p).2 (frozen p).1 s z (e i) b) 2 μ :=
      memLp_crossoverCoupledShearSiteCorrection K hK _ _ s (e i) b 2 (by norm_num)
    exact (hY.const_mul (u p i)).integrable_mul hF₂
  have hPoint (p : Ω) (hp : crossoverFrozenShearTransferHeight (frozen p) ≤ T) :
      (∫ z, |F (p, z) / s| ∂μ) ≤ G p := by
    have hTube := ginibreFrameClosingRowWeight_bounds_on_frozen_tube (frozen p) hp
    have h := integral_abs_crossoverCoupledShearSingleCorrection_sameRow_le
      hq hδ hδ' hBulk hk hn hW hH hD (frozen p).2 (frozen p).1 hTube.1 hTube.2 (u p) e f b c
    refine h.trans ?_
    change (C₁ + (2 * k : ℝ) * (V / 2 * (R ^ 2 * P p))) / (2 * s) ≤ G p
    have he : G p = ((C₁ + C₂) * (1 + P p)) / (2 * s) := by unfold G C; ring
    rw [he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (2 * k : ℝ) * (V / 2 * (R ^ 2 * P p)) = C₂ * P p by unfold C₂; ring]
    nlinarith only [h₂, mul_nonneg h₁ (hP p)]
  refine (lintegral_frozenTube_abs_le θ μ (crossoverFrozenShearTransferHeight ∘ frozen)
    (fun p ↦ F p / s) G (measurable_crossoverFrozenShearTransferHeight.comp hFrozen)
    hF hg (fun p _ ↦ hI p) hPoint hGI).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hPM : (∫ p, P p ∂θ) ≤ U := by
    unfold P
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ hUi i)]
    calc
      _ ≤ (∑ _ : J[n], U) / L := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hU i) hL.le
      _ = U := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, L]
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  unfold G
  rw [integral_const_mul, integral_add (integrable_const _) hPI, integral_const, probReal_univ, one_smul]
  have he : C * (1 + U) / s = C / s * (1 + U) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hPM 1) (div_nonneg hC hs.le)

end NHBandPoisson
