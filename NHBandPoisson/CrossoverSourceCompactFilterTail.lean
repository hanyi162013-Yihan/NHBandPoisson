module

public import NHBandPoisson.CrossoverSourceCompactFilteredQuadratic
public import NHBandPoisson.CrossoverSourceCyclicScoreTail
public import NHBandPoisson.CrossoverCompactBridgeStandardMoment

/-! The finite-window source quadratic approximates the exact cyclic
linear inverse-filter source with a uniform geometric expectation bound. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "V[" k "]" => (Fin k × Fin k → ℝ)

private theorem ginibreCyclicGeometricSum_crossoverSource_adjacent
    {J E : Type*} [AddCommGroup E] [Module ℝ E] (p : J → J)
    (a : ℝ) (K : ℕ) (Y : J → E) (i : J) :
    ginibreCyclicGeometricSum p a K (fun j ↦ (Y (p j), Y j)) i =
      (ginibreCyclicGeometricSum p a K Y (p i), ginibreCyclicGeometricSum p a K Y i) := by
  apply Prod.ext
  · simp only [ginibreCyclicGeometricSum, Prod.fst_sum, Prod.smul_mk]
    apply Finset.sum_congr rfl
    intro j _
    have hComm : p ((p^[j]) i) = (p^[j]) (p i) :=
      (Function.iterate_succ_apply' p j i).symm.trans (Function.iterate_succ_apply p j i)
    rw [hComm]
  · simp only [ginibreCyclicGeometricSum, Prod.snd_sum, Prod.smul_mk]

private theorem memLp_crossoverSource_product_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f g : Ω → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf' : eLpNorm f 2 μ ≤ ENNReal.ofReal B) (hg' : eLpNorm g 2 μ ≤ ENNReal.ofReal B) :
    MemLp (fun x ↦ (f x, g x)) 2 μ ∧ eLpNorm (fun x ↦ (f x, g x)) 2 μ ≤ ENNReal.ofReal (2 * B) := by
  have hMeas := hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable
  have hNorm (x : Ω) : ‖(f x, g x)‖ ≤ ‖f x‖ + ‖g x‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h₀ := eLpNorm_mono_real (p := (2 : ℝ≥0∞)) hMeas hNorm
  change eLpNorm (fun x ↦ (f x, g x)) 2 μ ≤ eLpNorm ((fun x ↦ ‖f x‖) + (fun x ↦ ‖g x‖)) 2 μ at h₀
  have h₁ := eLpNorm_add_le (f := fun x ↦ ‖f x‖) (g := fun x ↦ ‖g x‖)
    (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm _ hf.aestronglyMeasurable, eLpNorm_norm _ hg.aestronglyMeasurable] at h₁
  have hOfReal : ENNReal.ofReal B + ENNReal.ofReal B = ENNReal.ofReal (2 * B) := by
    rw [two_mul, ENNReal.ofReal_add hB hB]
  have h := h₀.trans (h₁.trans ((add_le_add hf' hg').trans_eq hOfReal))
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

set_option maxHeartbeats 4000000 in
theorem exists_eventually_integral_crossoverSourceCompactFilterTail_le
    (k : ℕ) {T : ℝ} (hT : 0 < T) (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (a b : ℕ → ℝ) {r : ℝ} (hr₀ : 0 < r) (hr : r < 1)
    (hCoef : ∀ᶠ j in atTop, 1 / 2 ≤ b j ∧ |-a j / b j| ≤ r)
    (ζ : G[k] → M[k]) (hζ : Measurable ζ) {C : ℝ} (hC : 0 ≤ C)
    (hMom : ∀ t : ℝ, 0 < t → t ≤ 1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ 2 η ∧ eLpNorm ζ 2 η ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let p (j : ℕ) : Fin (l j + 1) → Fin (l j + 1) := (finRotate (l j + 1)).symm
    let Z j (x : Fin (l j + 1) → G[k]) := crossoverCompactStandardizedLog ζ (t j) ∘ x
    let Y j (x : Fin (l j + 1) → G[k]) :=
      ginibreCyclicLinearFilterInverse (p j) (a j) (b j) (l j + 1) (Z j x)
    let YK K j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) :=
      (b j)⁻¹ • ginibreCyclicGeometricSum (p j) (-a j / b j) K (Z j x) i
    let F := crossoverSourceCompactAdjacentScore k
    let L K j (x : Fin (l j + 1) → G[k]) := t j * ∑ i : Fin (l j + 1),
      ‖F (Y j x (p j i), Y j x i) - F (YK K j x (p j i), YK K j x i)‖
    ∃ B > (0 : ℝ), ∀ K : ℕ, ∀ᶠ j in atTop,
      Integrable (L K j) (ν j) ∧ (∫ x, L K j x ∂ν j) ≤ B * r^K := by
  intro ν p Z Y YK F L
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  obtain ⟨A, hA, hBridge⟩ := exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    k hT l t ht ht₀ hTime hl ζ hζ 2 hC (by simpa only [Nat.cast_ofNat] using hMom)
  let Q := 2 * (k : ℝ)^4
  let A₀ := 2 * (2 * A) / (1-r)^2
  let B := 2 * T * (Q / 2) * ((2*A₀)^2 + 2*A₀^2) + 1
  have hB : 0 < B := by unfold B Q; positivity
  refine ⟨B, hB, fun K ↦ ?_⟩
  filter_upwards [hBridge, hCoef, hl.eventually_ge_atTop K,
    hTime.eventually_le_const (show T < 2*T by linarith)] with j hJ hAB hlJ hTj
  let z (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) : V[k] × V[k] := (Z j x (p j i), Z j x i)
  have hZ (i : Fin (l j + 1)) : MemLp (z i) 2 (ν j) ∧ eLpNorm (z i) 2 (ν j) ≤ ENNReal.ofReal (2*A) :=
    memLp_crossoverSource_product_le hA (hJ (p j i)).1 (hJ i).1 (hJ (p j i)).2 (hJ i).2
  have hMom₀ : ∀ p ∈ ({2, ((2 * 1 : ℕ) : ℝ≥0∞)} : Finset ℝ≥0∞), ∀ i,
      MemLp (z i) p (ν j) ∧ eLpNorm (z i) p (ν j) ≤ ENNReal.ofReal (2*A) := by
    intro p hp i
    have h : p = 2 := by simpa using hp
    subst p
    exact hZ i
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hU := integrable_and_integral_crossoverSourceCyclicScoreTail_le (ν j) (p j)
    F (continuous_crossoverSourceCompactAdjacentScore k)
    (by decide : 0 < (1 : ℕ)) hQ (by simpa only [pow_one] using norm_crossoverSourceCompactAdjacentScore_sub_le k)
    z (by positivity : 0 ≤ 2*A) hMom₀ hAB.1 hr₀ hAB.2 hr (Nat.succ_pos _) (show K ≤ l j + 1 by omega) (t j)
  let X₀ (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) :=
    ginibreCyclicLinearFilterInverse (p j) (a j) (b j) (l j + 1) (fun i ↦ z i x) i
  let Y₀ (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) :=
    (b j)⁻¹ • ginibreCyclicGeometricSum (p j) (-a j / b j) K (fun i ↦ z i x) i
  have hX (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) :
      X₀ i x = (Y j x (p j i), Y j x i) := by
    simp only [X₀, Y, z, ginibreCyclicLinearFilterInverse, ginibreCyclicGeometricSum_crossoverSource_adjacent,
      Prod.smul_mk]
  have hY (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) :
      Y₀ i x = (YK K j x (p j i), YK K j x i) := by
    simp only [Y₀, YK, z, ginibreCyclicGeometricSum_crossoverSource_adjacent, Prod.smul_mk]
  have hR : (fun x ↦ |t j| * ∑ i, ‖F (X₀ i x) - F (Y₀ i x)‖) = L K j := by
    funext x
    simp only [abs_of_pos (ht j), hX, hY, L]
  obtain ⟨hI, hBd⟩ := hU
  change Integrable (fun x ↦ |t j| * ∑ i, ‖F (X₀ i x) - F (Y₀ i x)‖) (ν j) at hI
  change (∫ x, |t j| * ∑ i, ‖F (X₀ i x) - F (Y₀ i x)‖ ∂ν j) ≤ _ at hBd
  rw [hR] at hI hBd
  refine ⟨hI, hBd.trans ?_⟩
  rw [abs_of_pos (ht j), Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hScale : t j * (l j + 1 : ℝ) ≤ 2*T := (mul_comm _ _).trans_le hTj
  change (t j * (l j + 1 : ℝ)) * (Q / 2) * ((2*A₀)^2 + 2*A₀^2) * r^K ≤ B * r^K
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr₀.le _)
  unfold B
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity))
    (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

end NHBandPoisson
