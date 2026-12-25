module

public import NHBandPoisson.CrossoverSpatialIntactAngularBudget
public import NHBandPoisson.CrossoverPositiveDefectSectorAction
public import NHBandPoisson.CrossoverCompactFrobeniusTracePairing
public import NHBandPoisson.GinibreMatrixHeatEnergy

/-! Each damaged angular pair leaves a quadratic reserve for its
surviving endpoint and a separate penalty for the exceptional steps. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "V[" k "]" => F[k] × F[k] → ℝ

set_option maxHeartbeats 4700000 in
theorem crossoverCompactDefectPrecision_form_le {l k : ℕ}
    (S : Finset (J[l])) (Y : J[l] → ComplexUnitary (F[k])) (x : J[l] → V[k])
    {a c : ℝ} (hc : 0 ≤ c) (hReserve : a ≤ c * (4 / Real.pi^2))
    (hChart : ∀ i ∉ S,
      let Ξ := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
      (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential (Complex.I • Ξ) ∧
        ginibreHilbertSchmidtSq Ξ ≤ Real.pi^2) :
    let I := crossoverPositiveRegularEdges S
    let Ξ i := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
    let b (p : J[l] × K[k]) := if p.1 ∈ S then 0 else x p.1 (ginibreHermitianRealIndex (k + 1) p.2)
    b ⬝ᵥ (crossoverPositiveDefectPrecision k 0 a S) *ᵥ b ≤
      (∑ i ∈ I, crossoverAngularPairQuadratic (Ξ ((finRotate (l + 1)).symm i)) (Ξ i)) +
        (c / 2) * ∑ i ∈ Finset.univ \ I, ginibreRingAngularGap Y i := by
  classical
  intro I Ξ b
  let p := (finRotate (l + 1)).symm
  let E (i : J[l]) := ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)
  let Q (i : J[l]) := ∑ z : K[k], (fun t => b (t,z)) ⬝ᵥ
    (crossoverDefectEdgePrecision 0 a S i) *ᵥ (fun t => b (t,z))
  have hForm : b ⬝ᵥ (crossoverPositiveDefectPrecision k 0 a S) *ᵥ b = ∑ i, Q i := by
    rw [crossoverPositiveDefectPrecision_form]
    simp only [crossoverDefectPrecision, sum_mulVec, dotProduct_sum, Q]
    exact Finset.sum_comm
  have hMem (i) : i ∈ I ↔ p i ∉ S ∧ i ∉ S := by simp [I, p, crossoverPositiveRegularEdges]
  have hSq (i) (hi : i ∉ S) : ∑ z, b (i,z)^2 = ginibreHilbertSchmidtSq (Ξ i) := by
    have h := Equiv.sum_comp (ginibreHermitianRealIndex (k + 1)) (fun z => x i z^2)
    simpa only [b, ite_eq_right hi, Ξ, ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates] using h
  have hCross (i j) (hi : i ∉ S) (hj : j ∉ S) : (∑ z, b (i,z) * b (j,z)) = (Ξ i * Ξ j).trace.re := by
    have h := Equiv.sum_comp (ginibreHermitianRealIndex (k + 1)) (fun z => x i z * x j z)
    simpa only [b, ite_eq_right hi, ite_eq_right hj, Ξ, trace_re_crossoverCompactFrobeniusCoordinates_mul] using h
  have hSite (i) :
      (if i ∈ S then (1/2 : ℝ) else a/2) * (∑ z, b (i,z)^2) ≤ (c/2) * E i := by
    by_cases hi : i ∈ S
    · simp only [b, hi, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (div_nonneg hc (by norm_num)) (ginibreAngularStepEnergy_nonneg _)
    · rw [ite_eq_right hi, hSq i hi]
      have hSmall := (hChart i hi).2
      have hLog := (hChart i hi).1
      have hHS : 0 ≤ ginibreHilbertSchmidtSq (Ξ i) := ginibreHilbertSchmidtSq_nonneg' _
      have hEnergy := (ginibreAngularStepEnergy_hermitian_exponential_bounds (Ξ i)
        (isHermitian_crossoverCompactFrobeniusCoordinates (x i)) (ginibreRingAngularIncrement Y i) hLog hSmall).1
      have hScale := mul_le_mul_of_nonneg_right hReserve hHS
      have hStep := mul_le_mul_of_nonneg_left hEnergy hc
      change (4 / Real.pi^2) * ginibreHilbertSchmidtSq (Ξ i) ≤ E i at hEnergy
      change c * ((4 / Real.pi^2) * ginibreHilbertSchmidtSq (Ξ i)) ≤ c * E i at hStep
      linarith only [hScale, hStep]
  have hPair (i) : Q i ≤ if i ∈ I then crossoverAngularPairQuadratic (Ξ (p i)) (Ξ i)
      else (c/2) * ginibreRingAngularGap Y i := by
    by_cases hi : i ∈ I
    · obtain ⟨hp, hHere⟩ := (hMem i).mp hi
      have hGood : ¬ (p i ∈ S ∨ i ∈ S) := fun h => h.elim hp hHere
      unfold Q crossoverDefectEdgePrecision
      rw [show (finRotate (l + 1)).symm i = p i from rfl, ite_eq_right hGood, ite_eq_left hi]
      simp only [crossoverPairPrecision_form, sub_zero, mul_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hPairCross : ∑ z : K[k], (2 * (1 / 18 : ℝ)) * b (p i,z) * b (i,z) =
          (1 / 9 : ℝ) * (Ξ (p i) * Ξ i).trace.re := by
        rw [← hCross (p i) i hp hHere, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hPairCross, hSq (p i) hp, hSq i hHere]
      unfold crossoverAngularPairQuadratic
      linarith
    · have hBad : p i ∈ S ∨ i ∈ S := by
        by_cases hp : p i ∈ S
        · exact Or.inl hp
        · exact Or.inr (Classical.byContradiction fun h => hi ((hMem i).mpr ⟨hp,h⟩))
      unfold Q crossoverDefectEdgePrecision
      rw [show (finRotate (l + 1)).symm i = p i from rfl, ite_eq_left hBad, ite_eq_right hi]
      simp only [crossoverPairPrecision_form, mul_zero, zero_mul, add_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      have he := add_le_add (hSite (p i)) (hSite i)
      rw [ginibreRingAngularGap_eq_energies]
      simpa only [E, p, mul_add] using he
  rw [hForm]
  refine (Finset.sum_le_sum fun i _ => hPair i).trans_eq ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ I) (f := fun i =>
    if i ∈ I then crossoverAngularPairQuadratic (Ξ (p i)) (Ξ i) else (c/2) * ginibreRingAngularGap Y i)]
  rw [Finset.mul_sum]
  exact (add_comm _ _).trans (by
    congr 1
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
    · exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)

set_option maxHeartbeats 3800000 in
theorem exists_crossoverOrdinaryIntactAngularWeight_le_defect_precision (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (S : Finset (J[l])) (n : ℕ) (Y : J[l] → ComplexUnitary (F[k])) (x : J[l] → V[k]) {a c : ℝ},
      0 ≤ c → a ≤ c * (4 / Real.pi^2) →
      (∀ i ∉ S,
        let Ξ := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
        (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential (Complex.I • Ξ) ∧
          ginibreHilbertSchmidtSq Ξ ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm Ξ ≤ δ) →
      let I := crossoverPositiveRegularEdges S
      let D := Finset.univ \ I
      let Ξ i := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
      let b (p : J[l] × K[k]) := if p.1 ∈ S then 0 else x p.1 (ginibreHermitianRealIndex (k + 1) p.2)
      crossoverOrdinaryIntactAngularWeight D n c Y ≤ Real.exp
        (-(n : ℝ) * (b ⬝ᵥ (crossoverPositiveDefectPrecision k 0 a S) *ᵥ b) +
          C * (n : ℝ) * (∑ i ∈ I, ((ginibreMatrixOperatorNorm (Ξ ((finRotate (l + 1)).symm i)))^4 +
            (ginibreMatrixOperatorNorm (Ξ i))^4)) -
          (c/2) * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i)) := by
  obtain ⟨δ, C, hδ, hC, H⟩ := exists_crossoverOrdinaryIntactAngularWeight_le_pair_quartic k
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro l hL S n Y x a c hc ha hChart I D Ξ b
  classical
  let p := (finRotate (l + 1)).symm
  have hΞ (i : J[l]) : (Ξ i).IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates (x i)
  have hStep (i : J[l]) (hi : i ∉ S) :
      ginibreRingAngularIncrement Y i = ginibreHermitianExponential (Ξ i) (hΞ i) :=
    Subtype.ext (hChart i hi).1
  have hReg (i : J[l]) (hi : i ∉ D) : p i ∉ S ∧ i ∉ S := by
    have hI : i ∈ I := by simpa [D] using hi
    simpa only [I, p, crossoverPositiveRegularEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hI
  have hW := H hL D n c Y Ξ hΞ (fun i hi => by
    have ⟨hPrev, hHere⟩ := hReg i hi
    exact ⟨hStep (p i) hPrev, hStep i hHere, (hChart _ hPrev).2.2, (hChart _ hHere).2.2⟩)
  have hD : Finset.univ \ D = I := by ext i; simp [D]
  rw [hD] at hW
  have hPrec := crossoverCompactDefectPrecision_form_le S Y x hc ha
    (fun i hi => ⟨(hChart i hi).1, (hChart i hi).2.1⟩)
  change b ⬝ᵥ crossoverPositiveDefectPrecision k 0 a S *ᵥ b ≤
    (∑ i ∈ I, crossoverAngularPairQuadratic (Ξ (p i)) (Ξ i)) +
      (c/2) * ∑ i ∈ D, ginibreRingAngularGap Y i at hPrec
  refine hW.trans (Real.exp_le_exp.mpr ?_)
  have hWeighted := mul_le_mul_of_nonneg_left hPrec (Nat.cast_nonneg (α := ℝ) n)
  change -(n : ℝ) * (∑ i ∈ I, crossoverAngularPairQuadratic (Ξ (p i)) (Ξ i)) +
      C * (n : ℝ) * (∑ i ∈ I, (ginibreMatrixOperatorNorm (Ξ (p i))^4 + ginibreMatrixOperatorNorm (Ξ i)^4)) -
      c * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i) ≤ _
  nlinarith only [hWeighted]

end NHBandPoisson
