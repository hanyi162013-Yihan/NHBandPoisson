module

public import NHBandPoisson.CrossoverSourceCompactFilteredBlock
public import NHBandPoisson.CrossoverFiniteProductScoreMoments
public import NHBandPoisson.CrossoverCompactStandardLogMoments

/-! Fixed truncations of the actual adjacent filtered quadratic have
uniform free-block coordinate variance at the crossover scaling. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "]" => (Fin k × Fin k → ℝ)
local notation "E[" k "]" => (Fin k → Fin k → ℂ)

def crossoverSourceCompactFilteredBlockScore (k K : ℕ) (a b : ℝ) (x : Fin (K + 1) → V[k]) : E[k] :=
  crossoverSourceCompactAdjacentScore k (crossoverSourceCompactFilteredBlockPair K a b x)

theorem continuous_crossoverSourceCompactFilteredBlockScore (k K : ℕ) (a b : ℝ) :
    Continuous (crossoverSourceCompactFilteredBlockScore k K a b) := by
  apply (continuous_crossoverSourceCompactAdjacentScore k).comp
  unfold crossoverSourceCompactFilteredBlockPair
  fun_prop

theorem norm_crossoverSourceCompactFilteredBlockScore_le (k K : ℕ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 2) (x : Fin (K + 1) → V[k]) :
    ‖crossoverSourceCompactFilteredBlockScore k K a b x‖ ≤
      (2 * (k : ℝ)^4 * (2 * K)^2) * ∑ j, ‖x j‖^2 := by
  have hZero : crossoverSourceCompactAdjacentScore k 0 = 0 := by
    funext i j
    simp [crossoverSourceCompactAdjacentScore, crossoverSourceAngularInverseQuadratic_eq]
  let R := ∑ j : Fin (K + 1), ‖x j‖^2
  have hR : 0 ≤ R := by unfold R; positivity
  have hSingle (j : Fin (K + 1)) : ‖x j‖ ≤ Real.sqrt R := by
    apply (Real.le_sqrt (norm_nonneg _ ) hR).mpr
    exact Finset.single_le_sum (f := fun j ↦ ‖x j‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hSum (e : Fin K → Fin (K + 1)) :
      ‖∑ j : Fin K, (b * a^j.val) • x (e j)‖ ≤ (2 * K) * Real.sqrt R := by
    refine (norm_sum_le _ _).trans ?_
    have hTerm (j : Fin K) : ‖(b * a^j.val) • x (e j)‖ ≤ 2 * Real.sqrt R := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      have hp : |a|^j.val ≤ 1 := pow_le_one₀ (abs_nonneg _) ha
      have hs : |b| * |a|^j.val ≤ 2 := by
        exact (mul_le_mul hb hp (pow_nonneg (abs_nonneg _) _) (by norm_num)).trans_eq (mul_one _)
      exact mul_le_mul hs (hSingle _) (norm_nonneg _) (by norm_num)
    exact (Finset.sum_le_sum fun j _ ↦ hTerm j).trans_eq (by simp [nsmul_eq_mul]; ring)
  let Y := crossoverSourceCompactFilteredBlockPair K a b x
  have hPair : ‖Y‖ ≤ (2 * K) * Real.sqrt R := by
    unfold Y crossoverSourceCompactFilteredBlockPair
    rw [Prod.norm_def]
    exact max_le (hSum _) (hSum _)
  have hQ := norm_crossoverSourceCompactAdjacentScore_sub_le k Y 0
  rw [hZero, sub_zero, norm_zero, max_eq_left (norm_nonneg _), sub_zero, mul_assoc, ← pow_two] at hQ
  change ‖crossoverSourceCompactAdjacentScore k Y‖ ≤ _
  refine hQ.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hPair 2) (by positivity)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hR, ← mul_assoc]

set_option maxHeartbeats 3800000 in
theorem exists_eventually_memLp_crossoverSourceCompactFilteredBlockScore
    (k K : ℕ) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (a b : ℕ → ℝ) (ha : ∀ᶠ j in atTop, |a j| ≤ 1) (hb : ∀ᶠ j in atTop, |b j| ≤ 2)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) {C : ℝ} (hC : 0 ≤ C)
    (hMom : ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 4 η ∧ eLpNorm ζ 4 η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let η j := H[k].withDensity (ginibreSpectralHeatKernel k (t j))
    let P j := Measure.pi (fun _ : Fin (K + 1) ↦ η j)
    let y j := crossoverCompactStandardizedLog ζ (t j)
    let F j (x : Fin (K + 1) → G[k]) :=
      Matrix.of (crossoverSourceCompactFilteredBlockScore k K (a j) (b j) (y j ∘ x))
    let f (i b : Fin k) (r : Fin 2) (j : ℕ) (x : Fin (K + 1) → G[k]) :=
      crossoverSourceComplexReadout r (F j x i b)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop, ∀ i b r, MemLp (f i b r j) 2 (P j) ∧ variance (f i b r j) (P j) ≤ B := by
  intro η P y F f
  let : ∀ j, IsProbabilityMeasure (η j) := fun j ↦ isProbabilityMeasure_ginibreSpectralHeatStep k (t j) (ht j)
  let D := 2 * (k : ℝ)^4 * (2 * K)^2
  have hD : 0 ≤ D := by unfold D; positivity
  let B := (D * (K + 1 : ℝ) * (2*C)^2)^2
  refine ⟨B, sq_nonneg _, ?_⟩
  filter_upwards [ha, hb, ht₀.eventually_le_const zero_lt_one] with j ha' hb' ht₁ i u r
  let R := (η j).map (y j)
  have hy : Measurable (y j) := measurable_crossoverCompactStandardizedLog ζ hζ _
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  obtain ⟨hLp, hN⟩ := hMom (t j) (ht j) ht₁
  obtain ⟨hLp₄, hN₄⟩ := memLp_and_eLpNorm_id_crossoverCompactStandardizedLog_map_le (η j) ζ hζ (ht j) hLp hN
  let g (x : Fin (K + 1) → V[k]) :=
    crossoverSourceComplexReadout r (crossoverSourceCompactFilteredBlockScore k K (a j) (b j) x i u)
  have hg : Continuous g := (crossoverSourceComplexReadout _).continuous.comp
    ((continuous_apply u).comp ((continuous_apply i).comp (continuous_crossoverSourceCompactFilteredBlockScore _ _ _ _)))
  have hgGrowth (x : Fin (K + 1) → V[k]) : ‖g x‖ ≤ D * ∑ j, ‖x j‖^2 := by
    let X := crossoverSourceCompactFilteredBlockScore k K (a j) (b j) x
    have hEntry : ‖X i u‖ ≤ ‖X‖ := (norm_le_pi_norm (X i) u).trans (norm_le_pi_norm X i)
    have hRead : ‖g x‖ ≤ ‖X i u‖ := by
      fin_cases r
      · simpa [g, X, crossoverSourceComplexReadout, Real.norm_eq_abs] using Complex.abs_re_le_norm (X i u)
      · simpa [g, X, crossoverSourceComplexReadout, Real.norm_eq_abs] using Complex.abs_im_le_norm (X i u)
    exact (hRead.trans hEntry).trans (norm_crossoverSourceCompactFilteredBlockScore_le k K ha' hb' x)
  let PR := Measure.pi (fun _ : Fin (K + 1) ↦ R)
  have hMap : MeasurePreserving (fun x : Fin (K + 1) → G[k] ↦ y j ∘ x) (P j) PR :=
    ⟨measurable_pi_iff.mpr fun n ↦ hy.comp (measurable_pi_apply n),
      Measure.pi_map_pi (fun _ ↦ hy.aemeasurable)⟩
  have hG := memLp_and_integral_sq_finiteProduct_of_powBound (J := Fin (K + 1)) R
    (show 0 < (2 : ℕ) by decide) (by positivity : 0 ≤ 2*C) hD
    (by norm_num at hLp₄ ⊢; exact hLp₄) (by norm_num at hN₄ ⊢; exact hN₄) g hg.measurable hgGrowth
  have hfLp : MemLp (f i u r j) 2 (P j) := hG.1.comp_measurePreserving hMap
  refine ⟨hfLp, (variance_le_expectation_sq hfLp.aestronglyMeasurable).trans ?_⟩
  have hI := integral_map hMap.aemeasurable (hg.measurable.pow_const 2).aestronglyMeasurable
  rw [hMap.map_eq] at hI
  change (∫ x, (g x)^2 ∂PR) = ∫ x, (f i u r j x)^2 ∂P j at hI
  change (∫ x, (f i u r j x)^2 ∂P j) ≤ B
  rw [← hI]
  simpa [B, Fintype.card_fin] using hG.2

end NHBandPoisson
