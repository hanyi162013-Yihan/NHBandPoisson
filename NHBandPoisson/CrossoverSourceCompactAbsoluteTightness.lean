module

public import NHBandPoisson.CrossoverSourceCompactMaskedConjugation

/-! A bounded macroscopic accumulated scale turns the uniform one-block
variance on compact bridges into tight total centered absolute mass. -/

@[expose] public noncomputable section

open Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

open scoped Matrix.Norms.Elementwise in
private theorem norm_crossoverSource_matrix_le_readout_sum {k : ℕ} (A : M[k]) :
    ‖fun i b : Fin k ↦ A i b‖ ≤ 2 * ∑ p : Fin k × Fin k × Fin 2,
      |crossoverSourceComplexReadout p.2.2 (A p.1 p.2.1)| := by
  let z (p : Fin k × Fin k × Fin 2) := |crossoverSourceComplexReadout p.2.2 (A p.1 p.2.1)|
  change ‖A‖ ≤ 2 * ∑ p, z p
  have hNonneg : 0 ≤ 2 * ∑ p, z p :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine (Matrix.norm_le_iff (A := A) hNonneg).mpr fun i b ↦ ?_
  have hBound (p : Fin k × Fin k × Fin 2) : z p ≤ ∑ p, z p :=
    Finset.single_le_sum (f := z) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans <| by
    have h₁ : |(A i b).re| ≤ ∑ p, z p := by simpa [z, crossoverSourceComplexReadout] using hBound (i,b,0)
    have h₂ : |(A i b).im| ≤ ∑ p, z p := by simpa [z, crossoverSourceComplexReadout] using hBound (i,b,1)
    linarith only [h₁,h₂]

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 6000000 in
theorem crossoverSourceCompact_blocks_absolute_tight
    (k N : ℕ) (l : ℕ → ℕ) (t a : ℕ → ℝ) (ht : ∀ j, 0 < t j) {T : ℝ} (hT : 0 < T)
    (hTime : Tendsto (fun j ↦ (l j + 1 : ℝ) * t j) atTop (𝓝 T))
    (hl : Tendsto l atTop atTop) {A : ℝ} (hA : 0 ≤ A)
    (hScale : ∀ᶠ j in atTop, (l j + 1 : ℝ) * |a j| ≤ A)
    (F : ℕ → (Fin (N + 1) → G[k]) → M[k]) (hF : ∀ j, Measurable (F j)) {B : ℝ} :
    let P j := Measure.pi (fun _ : Fin (N + 1) ↦ H[k].withDensity (ginibreSpectralHeatKernel k (t j)))
    let ν j := ginibreSpectralHeatBridge k (t j) (l j)
    let f (i b : Fin k) (r : Fin 2) (j : ℕ) (x : Fin (N + 1) → G[k]) :=
      crossoverSourceComplexReadout r (F j x i b)
    let M (j : ℕ) := Matrix.of (fun i b ↦ (⟨∫ x, f i b 0 j x ∂P j, ∫ x, f i b 1 j x ∂P j⟩ : ℂ))
    let X j (x : Fin (l j + 1) → G[k]) (i : Fin (l j + 1)) := if h : N + 1 ≤ l j + 1 then
      a j • (F j (x ∘ ginibreCyclicWindowIndex h i) - M j) else 0
    (∀ᶠ j in atTop, ∀ i b r, MemLp (f i b r j) 2 (P j) ∧ variance (f i b r j) (P j) ≤ B) →
    ∀ p > 0, ∃ C ≥ 0, ∀ᶠ j in atTop, (ν j).real {x | C < ∑ i, ‖X j x i‖} ≤ p := by
  intro P ν f M X hMoment p hp
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    isProbabilityMeasure_ginibreSpectralHeatBridge k (ht j) _
  let J := Fin k × Fin k × Fin 2
  obtain ⟨E, hE, hNorm⟩ := exists_crossoverSource_l2Norm_le_entrywise k
  obtain ⟨D, hD, hArc⟩ := exists_memLp_and_integral_sq_crossoverSourceCompactSubarc_le k
    (half_pos hT) (show T / 2 ≤ 2 * T by linarith)
  let U := 1 + D * ((N + 1 : ℝ) * ((2 : ℝ)^N * max B 0) * 4)
  let K := 2 * E * (Fintype.card J : ℝ) * U * A
  have hU : 0 ≤ U := by unfold U; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  let C := K / p + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC.le, ?_⟩
  have hlo := hTime.eventually_const_le (half_lt_self hT)
  have hhi := hTime.eventually_le_const (show T < 2 * T by linarith)
  filter_upwards [hScale, hlo, hhi, hl.eventually_ge_atTop (6 * N + 3), hMoment] with j hSc hLo hHi hL hj
  have hFit : N + 1 ≤ l j := by omega
  have hFit' : N + 1 ≤ l j + 1 := by omega
  let Z (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) := F j (x ∘ ginibreCyclicWindowIndex hFit' i) - M j
  let f₀ (v : J) := f v.1 v.2.1 v.2.2 j
  let g (i : Fin (l j + 1)) (v : J) (x : Fin (l j + 1) → G[k]) :=
    f₀ v (x ∘ ginibreCyclicWindowIndex hFit' i) - ∫ z, f₀ v z ∂P j
  have hMeas (v : J) : Measurable (f₀ v) :=
    (crossoverSourceComplexReadout _).continuous.measurable.comp
      ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hF j)))
  have hRead (v : J) (i : Fin (l j + 1)) (x : Fin (l j + 1) → G[k]) :
      crossoverSourceComplexReadout v.2.2 (Z i x v.1 v.2.1) = g i v x := by
    have hMean : crossoverSourceComplexReadout v.2.2 (M j v.1 v.2.1) = ∫ x, f₀ v x ∂P j := by
      rcases v with ⟨b,c,r⟩
      fin_cases r <;> simp [M, crossoverSourceComplexReadout, f₀]
    simp only [Z, Matrix.sub_apply, map_sub, hMean, g, f₀, f]
  have hLp (i : Fin (l j + 1)) (v : J) : MemLp (g i v) 2 (ν j) ∧
      (∫ x, (g i v x)^2 ∂ν j) ≤ U - 1 := by
    obtain ⟨hInt, hBound⟩ := hArc (ht j) (l j) 1 N hFit (by omega) hLo hHi i (f₀ v) (hMeas v)
      (hj v.1 v.2.1 v.2.2).1
    let Z₀ (x : Fin (l j + 1) → G[k]) :=
      ∑ i' : Fin 1, (crossoverCyclicBlockScore hFit' (f₀ v) x
        (ginibreCyclicWindowIndex (by omega : 1 ≤ l j + 1) i i') - ∫ z, f₀ v z ∂P j)
    have hSum : Z₀ = g i v := by
      funext x
      unfold Z₀
      rw [Fin.sum_univ_one]
      have hi : ginibreCyclicWindowIndex (by omega : 1 ≤ l j + 1) i (0 : Fin 1) = i := by
        simp [ginibreCyclicWindowIndex, finCycle_apply, Fin.castLE_zero]
      rw [hi]
      rfl
    change MemLp Z₀ 2 (ν j) at hInt
    change (∫ x, (Z₀ x)^2 ∂ν j) ≤ _ at hBound
    rw [hSum] at hInt hBound
    refine ⟨hInt, hBound.trans ?_⟩
    have hVar : variance (f₀ v) (P j) ≤ max B 0 := (hj v.1 v.2.1 v.2.2).2.trans (le_max_left _ _)
    have hv := mul_le_mul_of_nonneg_left hVar
      (show 0 ≤ D * ((N + 1 : ℝ) * (2 : ℝ)^N * 4) by positivity)
    simpa only [U, add_sub_cancel_left, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_left_comm, mul_comm] using hv
  have hFirst (i : Fin (l j + 1)) (v : J) :
      Integrable (fun x ↦ |g i v x|) (ν j) ∧ (∫ x, |g i v x| ∂ν j) ≤ U := by
    obtain ⟨hI, hI₂⟩ := hLp i v
    have hAbs := (hI.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).abs
    have hSq := (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
    refine ⟨hAbs, (integral_mono hAbs ((integrable_const (1 : ℝ)).add hSq) fun x ↦ ?_).trans ?_⟩
    · change |g i v x| ≤ 1 + (g i v x)^2
      nlinarith only [sq_nonneg (|g i v x| - 1), sq_abs (g i v x), sq_nonneg (g i v x)]
    · change (∫ x, (1 : ℝ) + (g i v x)^2 ∂ν j) ≤ U
      rw [integral_add (integrable_const (1 : ℝ)) hSq]
      have hOne : (∫ _x, (1 : ℝ) ∂ν j) = 1 := by simp
      rw [hOne]
      linarith only [hI₂]
  let R (x : Fin (l j + 1) → G[k]) := (2 * E * |a j|) * ∑ i, ∑ v : J, |g i v x|
  have hRi (i : Fin (l j + 1)) : Integrable (fun x ↦ ∑ v : J, |g i v x|) (ν j) :=
    integrable_finsetSum _ (fun v _ ↦ (hFirst i v).1)
  have hR : Integrable R (ν j) := (integrable_finsetSum _ (fun i _ ↦ hRi i)).const_mul _
  have hR₀ (x : Fin (l j + 1) → G[k]) : 0 ≤ R x := by unfold R; positivity
  have hMass (x : Fin (l j + 1) → G[k]) : (∑ i, ‖X j x i‖) ≤ R x := by
    have hi (i : Fin (l j + 1)) : ‖X j x i‖ ≤ (2 * E * |a j|) * ∑ v : J, |g i v x| := by
      rw [show X j x i = a j • Z i x by simp only [X, dite_eq_left hFit', Z], norm_smul, Real.norm_eq_abs]
      have hNorm₁ : ‖Z i x‖ ≤ E * (2 * ∑ v : J, |g i v x|) := by
        refine (hNorm _).trans (mul_le_mul_of_nonneg_left ?_ hE.le)
        simpa only [hRead] using norm_crossoverSource_matrix_le_readout_sum (Z i x)
      exact (mul_le_mul_of_nonneg_left hNorm₁ (abs_nonneg _)).trans_eq (by ring)
    exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by simp [R, Finset.mul_sum])
  have hRBound : (∫ x, R x ∂ν j) ≤ K := by
    unfold R
    rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hRi i)]
    have hSum : (∑ i : Fin (l j + 1), ∫ x, ∑ v : J, |g i v x| ∂ν j) ≤
        (l j + 1 : ℝ) * ((Fintype.card J : ℝ) * U) := by
      have hInner (i : Fin (l j + 1)) :
          (∫ x, ∑ v : J, |g i v x| ∂ν j) ≤ (Fintype.card J : ℝ) * U := by
        rw [integral_finsetSum _ (fun v _ ↦ (hFirst i v).1)]
        exact (Finset.sum_le_sum (fun v _ ↦ (hFirst i v).2)).trans_eq (by simp [nsmul_eq_mul])
      exact (Finset.sum_le_sum fun i _ ↦ hInner i).trans_eq (by simp [nsmul_eq_mul, Nat.cast_add])
    refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans ?_
    have hBnd := mul_le_mul_of_nonneg_left hSc
      (show 0 ≤ 2 * E * (Fintype.card J : ℝ) * U by positivity)
    simpa only [K, mul_assoc, mul_left_comm, mul_comm] using hBnd
  have hSet : {x | C < ∑ i, ‖X j x i‖} ⊆ {x | C ≤ R x} :=
    fun x hx ↦ (lt_of_lt_of_le hx (hMass x)).le
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall hR₀) hR C
  have hFinal := (mul_le_mul_of_nonneg_left (measureReal_mono hSet (measure_ne_top _ _)) hC.le).trans
    (hMarkov.trans hRBound)
  apply le_of_mul_le_mul_left (hFinal.trans ?_) hC
  have hEq : C * p = K + p := by unfold C; field_simp
  linarith only [hEq, hp]

end NHBandPoisson
