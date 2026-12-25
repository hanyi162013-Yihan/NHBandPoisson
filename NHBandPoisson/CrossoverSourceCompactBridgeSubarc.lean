module

public import NHBandPoisson.CrossoverCompactBridgeBlockConcentration

/-! The compact heat bridge controls centered finite-range scores on
each proper deterministic subarc. The extra block length contributes
only the fixed number of sites needed to read the first block. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

private theorem crossoverSourceCompactBlockIndex_eq {L m N : ℕ} [NeZero L]
    (hW : N + m ≤ L) (hN : N + 1 ≤ L) (start : Fin L) (i : Fin m) :
    ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex (Fin.natAdd N i)
        (Nat.le_add_right N i.val) =
      ginibreCyclicWindowIndex hN (ginibreCyclicWindowIndex (by omega : m ≤ L) start i) := by
  funext a
  let e := crossoverBackwardBlockIndex (Fin.natAdd N i) (Nat.le_add_right N i.val)
  have hval : (e a).val = i.val + a.val := by
    change N + i.val - N + a.val = i.val + a.val
    omega
  have he : Fin.castLE hW (e a) = Fin.castLE hN a + Fin.castLE (by omega : m ≤ L) i := by
    apply Fin.ext
    have hLt : a.val + i.val < L := by have ha := a.isLt; have hi := i.isLt; omega
    simp only [Fin.val_castLE, Fin.val_add, Nat.mod_eq_of_lt hLt, hval]
    omega
  change Fin.castLE hW (e a) + start = Fin.castLE hN a + (Fin.castLE (by omega : m ≤ L) i + start)
  rw [he, add_assoc]

theorem sum_crossoverCyclicBlockScore_eq_crossoverSourceCompactArc {X : Type*} {L m N : ℕ} [NeZero L]
    (hm : m ≤ L) (hW : N + m ≤ L) (hN : N + 1 ≤ L) (start : Fin L)
    (F : (Fin (N + 1) → X) → ℝ) (x : Fin L → X) (c : ℝ) :
    (∑ i : Fin (N + m), if hi : N ≤ i.val then
      F (x ∘ ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex i hi) - c else 0) =
      ∑ i : Fin m, (crossoverCyclicBlockScore hN F x (ginibreCyclicWindowIndex hm start i) - c) := by
  rw [Fin.sum_univ_add]
  have hZero : (∑ i : Fin N, if hi : N ≤ (Fin.castAdd m i).val then
      F (x ∘ ginibreCyclicWindowIndex hW start ∘ crossoverBackwardBlockIndex (Fin.castAdd m i) hi)
        - c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact dite_eq_right (not_le_of_gt i.isLt)
  rw [hZero, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  have hi : N ≤ (Fin.natAdd N i).val := by simp
  rw [dite_eq_left hi, crossoverSourceCompactBlockIndex_eq hW hN start i]
  rfl

theorem exists_memLp_and_integral_sq_crossoverSourceCompactSubarc_le
    (k : ℕ) {TMin TMax : ℝ} (hMin : 0 < TMin) (hMax : TMin ≤ TMax) :
    ∃ D > 0, ∀ {t : ℝ}, 0 < t → ∀ (l m N : ℕ) (hm : N + m ≤ l),
      l + 1 ≤ 3 * (l + 1 - (N + m)) → TMin ≤ (l + 1 : ℝ) * t →
        (l + 1 : ℝ) * t ≤ TMax →
      ∀ (start : Fin (l + 1)) (F : (Fin (N + 1) → G[k]) → ℝ), Measurable F →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      let P := Measure.pi (fun _ : Fin (N + 1) ↦ η)
      let ν := ginibreSpectralHeatBridge k t l
      let Y (x : Fin (l + 1) → G[k]) := ∑ i : Fin m,
        (crossoverCyclicBlockScore (by omega : N + 1 ≤ l + 1) F x
          (ginibreCyclicWindowIndex (by omega : m ≤ l + 1) start i) - ∫ z, F z ∂P)
      MemLp F 2 P → MemLp Y 2 ν ∧
        (∫ x, (Y x)^2 ∂ν) ≤ D * (((N + m : ℕ) : ℝ) * ((2 : ℝ)^N * variance F P) * 4) := by
  obtain ⟨D, hD, hArc⟩ := exists_memLp_and_integral_sq_crossoverCompactBridgeBlockScore_le k hMin hMax
  refine ⟨D, hD, ?_⟩
  intro t ht l m N hm hReserve hLo hHi start F hF η P ν Y hLp
  let Z (x : Fin (l + 1) → G[k]) := ∑ i : Fin (N + m), if hi : N ≤ i.val then
      F (x ∘ ginibreCyclicWindowIndex (hm.trans (Nat.le_succ _)) start ∘
        crossoverBackwardBlockIndex i hi) - ∫ z, F z ∂P else 0
  have h : MemLp Z 2 ν ∧ (∫ x, (Z x)^2 ∂ν) ≤
      D * (((N + m : ℕ) : ℝ) * ((2 : ℝ)^N * variance F P) * 4) :=
    hArc ht l (N + m) N hm hReserve hLo hHi start F hF hLp
  have hY : Z = Y := by
    funext x
    exact sum_crossoverCyclicBlockScore_eq_crossoverSourceCompactArc
      (by omega) (hm.trans (Nat.le_succ _)) (by omega) start F x _
  rwa [hY] at h

set_option maxHeartbeats 1800000 in
theorem tendsto_measureReal_abs_crossoverSourceCompactSubarc_gt
    (k N : ℕ) (l m : ℕ → ℕ) (hFit : ∀ j, N + m j ≤ l j)
    (hReserve : ∀ᶠ j in atTop, l j + 1 ≤ 3 * (l j + 1 - (N + m j)))
    (t a : ℕ → ℝ) (ht : ∀ j, 0 < t j) {T : ℝ} (hT : 0 < T)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hScale : Tendsto (fun j ↦ ((N + m j : ℕ) : ℝ) * (a j)^2) atTop (𝓝 0))
    (start : ∀ j, Fin (l j + 1)) (F : ℕ → (Fin (N + 1) → G[k]) → ℝ)
    (hF : ∀ j, Measurable (F j)) {B : ℝ} :
    let P j := Measure.pi (fun _ : Fin (N + 1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t j)))
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let Y j (x : Fin (l j + 1) → G[k]) := a j * ∑ i : Fin (m j),
      (crossoverCyclicBlockScore (by have := hFit j; omega : N + 1 ≤ l j + 1) (F j) x
        (ginibreCyclicWindowIndex (by have := hFit j; omega : m j ≤ l j + 1) (start j) i) -
        ∫ z, F j z ∂P j)
    (∀ᶠ j in atTop, MemLp (F j) 2 (P j) ∧ variance (F j) (P j) ≤ B) →
    ∀ ε > 0, Tendsto (fun j ↦ (ν j).real {x | ε < |Y j x|}) atTop (𝓝 0) := by
  intro P ν Y hMoment ε hε
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  have hLo := hTime.eventually_const_le (half_lt_self hT)
  have hHi := hTime.eventually_le_const (show T < 2 * T by linarith)
  obtain ⟨D, hD, hArc⟩ := exists_memLp_and_integral_sq_crossoverSourceCompactSubarc_le k
    (half_pos hT) (show T / 2 ≤ 2 * T by linarith)
  have hBd : ∀ᶠ j in atTop, Integrable (fun x ↦ (Y j x)^2) (ν j) ∧
      (∫ x, (Y j x)^2 ∂ν j) ≤ (D * ((2 : ℝ)^N * B) * 4) * (((N + m j : ℕ) : ℝ) * (a j)^2) := by
    filter_upwards [hReserve, hLo, hHi, hMoment] with j hR hL hU hj
    let Z (x : Fin (l j + 1) → G[k]) := ∑ i : Fin (m j),
      (crossoverCyclicBlockScore (by have := hFit j; omega : N + 1 ≤ l j + 1) (F j) x
        (ginibreCyclicWindowIndex (by have := hFit j; omega : m j ≤ l j + 1) (start j) i) -
        ∫ z, F j z ∂P j)
    have hZ : MemLp Z 2 (ν j) ∧
        (∫ x, (Z x)^2 ∂ν j) ≤ D * (((N + m j : ℕ) : ℝ) * ((2 : ℝ)^N * variance (F j) (P j)) * 4) :=
      hArc (ht j) (l j) (m j) N (hFit j) hR hL hU (start j) (F j) (hF j) hj.1
    have hLp : MemLp (Y j) 2 (ν j) := hZ.1.const_mul (a j)
    refine ⟨(memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp, ?_⟩
    change (∫ x, (a j * Z x)^2 ∂ν j) ≤ _
    simp only [mul_pow, integral_const_mul]
    calc
      _ ≤ (a j)^2 * (D * (((N + m j : ℕ) : ℝ) * ((2 : ℝ)^N * variance (F j) (P j)) * 4)) :=
        mul_le_mul_of_nonneg_left hZ.2 (sq_nonneg _)
      _ ≤ (a j)^2 * (D * (((N + m j : ℕ) : ℝ) * ((2 : ℝ)^N * B) * 4)) := by
        gcongr
        exact hj.2
      _ = _ := by ring
  have hSq : Tendsto (fun j ↦ ∫ x, (Y j x)^2 ∂ν j) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hBd.mono fun _ h ↦ h.2) ?_
    simpa only [mul_zero] using hScale.const_mul (D * ((2 : ℝ)^N * B) * 4)
  exact tendsto_measureReal_abs_gt_of_tendsto_integral_sq ν Y (hBd.mono fun _ h ↦ h.1) hSq hε

end NHBandPoisson
