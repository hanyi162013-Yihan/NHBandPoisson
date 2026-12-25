module

public import NHBandPoisson.OpenPathFlatEndpointEnergy

/-! Supporting lower bounds for the endpoint and interior energies,
with strictness obtained from the exponential mean inequality. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem ratioEnergy_sub_ge_logRatio {q D D₀ : ℝ} (hq : 0 ≤ q) (hD : 0 < D) (hD₀ : 0 < D₀) :
    (1 - 3 * q / D₀) * Real.log (D / D₀) ≤ ratioEnergy q D - ratioEnergy q D₀ := by
  let L := Real.log (D / D₀)
  let a := 3 * q / D₀
  have ha : 0 ≤ a := by unfold a; positivity
  have hExp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-L)) ha
  have hE : Real.exp (-L) = D₀ / D := by
    unfold L
    rw [Real.exp_neg, Real.exp_log (div_pos hD hD₀), inv_div]
  rw [hE] at hExp
  have hLog : Real.log (D / 3) - Real.log (D₀ / 3) = L := by
    unfold L
    rw [Real.log_div hD.ne' (by norm_num), Real.log_div hD₀.ne' (by norm_num), Real.log_div hD.ne' hD₀.ne']
    ring
  have hFrac : a * (D₀ / D) = q * (3 / D) := by
    unfold a
    field_simp [hD.ne', hD₀.ne']
  have h0 : q * (3 / D₀) = a := by unfold a; ring
  have hEq : ratioEnergy q D - ratioEnergy q D₀ =
      L + a * (D₀ / D) - a := by
    unfold ratioEnergy
    linarith only [hLog, hFrac, h0]
  rw [hEq]
  change (1 - a) * L ≤ _
  linarith only [hExp]

/-- The arithmetic mean of the coordinates is below the logarithm of
their mean exponentials, strictly unless the coordinates are constant. -/
theorem mean_le_log_mean_exp {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    let m := (∑ i, x i) / (Fintype.card I : ℝ)
    let H := Real.log ((∑ i, Real.exp (x i)) / (Fintype.card I : ℝ))
    m ≤ H ∧ ((∃ i, x i ≠ m) → m < H) := by
  intro m H
  let n : ℝ := Fintype.card I
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let A (i : I) := x i - m + 1
  let B (i : I) := Real.exp (x i - m)
  have hA : (∑ i, A i) = n := by
    unfold A
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change (∑ i, x i) - n * ((∑ i, x i) / n) + n = n
    field_simp [hn.ne']
    ring
  have hB : (∑ i, B i) = (∑ i, Real.exp (x i)) / Real.exp m := by
    simp_rw [B, Real.exp_sub, div_eq_mul_inv, ← Finset.sum_mul]
  have hp (i : I) : A i ≤ B i := Real.add_one_le_exp _
  have hSum : n ≤ ∑ i, B i := hA ▸ Finset.sum_le_sum (fun i _ ↦ hp i)
  have hsumPos : 0 < (∑ i, Real.exp (x i)) / n :=
    div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty) hn
  have hle (h : n ≤ ∑ i, B i) : m ≤ H := by
    rw [hB] at h
    apply (Real.le_log_iff_exp_le hsumPos).mpr
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos m)).mp h
  refine ⟨hle hSum, ?_⟩
  rintro ⟨i, hi⟩
  have hi' : A i < B i := Real.add_one_lt_exp (sub_ne_zero.mpr hi)
  have hlt : (∑ j, A j) < ∑ j, B j :=
    Finset.sum_lt_sum (fun j _ ↦ hp j) ⟨i, Finset.mem_univ i, hi'⟩
  rw [hA, hB] at hlt
  apply (Real.lt_log_iff_exp_lt hsumPos).mpr
  apply (lt_div_iff₀ hn).mpr
  rw [mul_comm]
  exact (lt_div_iff₀ (Real.exp_pos m)).mp hlt

theorem openPathEndpointEnergy_sub_tangent_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2 / 3) (u : ℝ) :
    let g := openPathEndpointEnergy q u 1 - openPathEndpointEnergy q u 0 - ((2 - 3 * q) / 4) * u
    0 ≤ g ∧ (q < 2 / 3 → u ≠ 0 → 0 < g) := by
  intro g
  let D := 1 + Real.exp u
  let a := 1 - 3 * q / 2
  have ha : 0 ≤ a := by unfold a; linarith only [hq']
  have hD : 0 < D := by unfold D; positivity
  have hqE := ratioEnergy_sub_ge_logRatio (D := D) (D₀ := 2) hq hD (by norm_num)
  have hLog : u / 2 ≤ Real.log (D / 2) ∧ (u ≠ 0 → u / 2 < Real.log (D / 2)) := by
    have h := mean_le_log_mean_exp (![0, u] : Fin 2 → ℝ)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Real.exp_zero, zero_add] at h
    refine ⟨h.1, fun hu ↦ h.2 ⟨0, ?_⟩⟩
    simp only [Matrix.cons_val_zero]
    intro he
    apply hu
    linarith only [he]
  have hg : g = ratioEnergy q D - ratioEnergy q 2 - a * (u / 2) := by
    unfold g a D openPathEndpointEnergy
    simp only [one_mul, zero_mul, Real.exp_zero, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  rw [hg]
  refine ⟨?_, ?_⟩
  · linarith only [(mul_le_mul_of_nonneg_left hLog.1 ha).trans hqE]
  · intro hq'' hu
    have hpos : 0 < a := by unfold a; linarith only [hq'']
    linarith only [(mul_lt_mul_of_pos_left (hLog.2 hu) hpos).trans_le hqE]

theorem localEnergy_sub_flat_tangent_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (u v : ℝ) :
    let g := localEnergy q u v - localEnergy q 0 0 - ((1 - q) / 3) * (v - u)
    0 ≤ g ∧ (q < 1 → (u ≠ 0 ∨ v ≠ 0) → 0 < g) := by
  intro g
  let D := neighborhoodRatio u v
  let a := 1 - q
  have ha : 0 ≤ a := sub_nonneg.mpr hq'
  have hqE := ratioEnergy_sub_ge_logRatio (D := D) (D₀ := 3) hq (neighborhoodRatio_pos u v) (by norm_num)
  have hLog : (v - u) / 3 ≤ Real.log (D / 3) ∧
      ((u ≠ 0 ∨ v ≠ 0) → (v - u) / 3 < Real.log (D / 3)) := by
    have h := mean_le_log_mean_exp (![0, -u, v] : Fin 3 → ℝ)
    have hm : (∑ i : Fin 3, (![0, -u, v] : Fin 3 → ℝ) i) / (Fintype.card (Fin 3) : ℝ) = (v - u) / 3 := by
      norm_num [Fin.sum_univ_three]
      ring
    have hD' : (∑ i : Fin 3, Real.exp ((![0, -u, v] : Fin 3 → ℝ) i)) / (Fintype.card (Fin 3) : ℝ) = D / 3 := by
      norm_num [Fin.sum_univ_three, D, neighborhoodRatio]
    rw [hm, hD'] at h
    refine ⟨h.1, fun h' ↦ h.2 ?_⟩
    by_cases hZ : (v - u) / 3 = 0
    · obtain hu | hv := h'
      · exact ⟨1, by simp [hZ, hu]⟩
      · exact ⟨2, by simp [hZ, hv]⟩
    · exact ⟨0, by simpa using Ne.symm hZ⟩
  have hg : g = ratioEnergy q D - ratioEnergy q 3 - a * ((v - u) / 3) := by
    unfold g a D localEnergy
    norm_num [neighborhoodRatio]
    ring
  have he : (1 - 3 * q / 3) = a := by unfold a; ring
  rw [he] at hqE
  rw [hg]
  refine ⟨?_, ?_⟩
  · linarith only [(mul_le_mul_of_nonneg_left hLog.1 ha).trans hqE]
  · intro hq'' h
    linarith only [(mul_lt_mul_of_pos_left (hLog.2 h) (sub_pos.mpr hq'')).trans_le hqE]

end NHBandPoisson
