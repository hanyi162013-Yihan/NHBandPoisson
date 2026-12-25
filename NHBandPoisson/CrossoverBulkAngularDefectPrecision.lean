module

public import NHBandPoisson.CrossoverBulkAngularPairQuartic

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
theorem crossoverBulkCompactDefectPrecision_form_le {l k : ℕ}
    (S : Finset (J[l])) (Y : J[l] → ComplexUnitary (F[k])) (x : J[l] → V[k])
    {a c : ℝ} (q : ℝ) (hc : 0 ≤ c) (hReserve : a ≤ c * (4 / Real.pi^2))
    (hChart : ∀ i ∉ S,
      let Ξ := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
      (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential (Complex.I • Ξ) ∧
        ginibreHilbertSchmidtSq Ξ ≤ Real.pi^2) :
    let I := crossoverPositiveRegularEdges S
    let Ξ i := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
    let b (p : J[l] × K[k]) := if p.1 ∈ S then 0 else x p.1 (ginibreHermitianRealIndex (k + 1) p.2)
    b ⬝ᵥ (crossoverPositiveDefectPrecision k q a S) *ᵥ b ≤
      (∑ i ∈ I, crossoverBulkAngularPairQuadratic q (Ξ ((finRotate (l + 1)).symm i)) (Ξ i)) +
        (c / 2) * ∑ i ∈ Finset.univ \ I, ginibreRingAngularGap Y i := by
  classical
  intro I Ξ b
  let p := (finRotate (l + 1)).symm
  let E (i : J[l]) := ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)
  let Q (i : J[l]) := ∑ z : K[k], (fun t => b (t,z)) ⬝ᵥ
    (crossoverDefectEdgePrecision q a S i) *ᵥ (fun t => b (t,z))
  have hForm : b ⬝ᵥ (crossoverPositiveDefectPrecision k q a S) *ᵥ b = ∑ i, Q i := by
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
  have hPair (i) : Q i ≤ if i ∈ I then crossoverBulkAngularPairQuadratic q (Ξ (p i)) (Ξ i)
      else (c/2) * ginibreRingAngularGap Y i := by
    by_cases hi : i ∈ I
    · obtain ⟨hp, hHere⟩ := (hMem i).mp hi
      have hGood : ¬ (p i ∈ S ∨ i ∈ S) := fun h => h.elim hp hHere
      unfold Q crossoverDefectEdgePrecision
      rw [show (finRotate (l + 1)).symm i = p i from rfl, ite_eq_right hGood, ite_eq_left hi]
      simp only [crossoverPairPrecision_form, sub_zero, mul_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hPairCross : ∑ z : K[k], (2 * ((1-2*q) / 18 : ℝ)) * b (p i,z) * b (i,z) =
          ((1-2*q) / 9 : ℝ) * (Ξ (p i) * Ξ i).trace.re := by
        rw [← hCross (p i) i hp hHere, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [hPairCross, hSq (p i) hp, hSq i hHere]
      unfold crossoverBulkAngularPairQuadratic
      ring_nf
      exact le_rfl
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
    if i ∈ I then crossoverBulkAngularPairQuadratic q (Ξ (p i)) (Ξ i) else (c/2) * ginibreRingAngularGap Y i)]
  rw [Finset.mul_sum]
  exact (add_comm _ _).trans (by
    congr 1
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
    · exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)

def crossoverBulkOrdinaryIntactAngularWeight {k l : ℕ} (D : Finset J[l]) (n : ℕ) (q c : ℝ)
    (Y : J[l]→ComplexUnitary F[k]) : ℝ :=
  (∏ i ∈ Finset.univ \ D,crossoverBulkOrdinaryAngularSiteWeight q n (ginibreRingRadialAngularFactor Y i)) *
    Real.exp (-c*(n:ℝ)*∑ i ∈ D,ginibreRingAngularGap Y i)

set_option maxHeartbeats 2400000 in
theorem exists_crossoverBulkOrdinaryIntactAngularWeight_le_pair_quartic (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (D : Finset (Fin (l + 1))) (n : ℕ) (q c : ℝ),0≤q → q≤1 → ∀ (Y : Fin (l + 1) → ComplexUnitary (Fin (k + 1)))
        (Ξ : Fin (l + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      ∀ hΞ : ∀ i : Fin (l + 1), (Ξ i).IsHermitian,
      (∀ (i : Fin (l + 1)), i ∉ D → let j := (finRotate (l + 1)).symm i;
        ginibreRingAngularIncrement Y j = ginibreHermitianExponential (Ξ j) (hΞ j) ∧
        ginibreRingAngularIncrement Y i = ginibreHermitianExponential (Ξ i) (hΞ i) ∧
        ginibreMatrixOperatorNorm (Ξ j) ≤ δ ∧ ginibreMatrixOperatorNorm (Ξ i) ≤ δ) →
      crossoverBulkOrdinaryIntactAngularWeight D n q c Y ≤
        Real.exp (-(n : ℝ) * (∑ i ∈ Finset.univ \ D,
            crossoverBulkAngularPairQuadratic q (Ξ ((finRotate (l + 1)).symm i)) (Ξ i)) +
          C * (n : ℝ) * (∑ i ∈ Finset.univ \ D, ((ginibreMatrixOperatorNorm (Ξ ((finRotate (l + 1)).symm i)))^4 +
            (ginibreMatrixOperatorNorm (Ξ i))^4)) -
          c * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i)) := by
  obtain ⟨δ, C, hδ, hC, H⟩ := exists_crossoverBulkOrdinaryAngularSiteWeight_le_pair_quartic (Nat.succ_pos k)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro l hL D n q c hq hq₁ Y Ξ hΞ hReg
  classical
  let ψ := crossoverBulkAngularPairQuadratic (k:=k+1) q
  let X (i : Fin (l + 1)) := Ξ ((finRotate (l + 1)).symm i)
  let v (i : Fin (l + 1)) := ginibreMatrixOperatorNorm (X i)^4 + ginibreMatrixOperatorNorm (Ξ i)^4
  have hSite (i : Fin (l + 1)) (hi : i ∈ Finset.univ \ D) :
      crossoverBulkOrdinaryAngularSiteWeight q n (ginibreRingRadialAngularFactor Y i) ≤
        Real.exp (-(n : ℝ) * ψ (X i) (Ξ i) + C * (n : ℝ) * v i) := by
    obtain ⟨hPrev, hHere, hp, hh⟩ := hReg i (Finset.mem_sdiff.mp hi).2
    rw [ginibreRingRadialAngularFactor_eq_exponential_of_pair hL Y i (X i) (Ξ i) (hΞ _) (hΞ i) hPrev hHere]
    exact H _ _ (hΞ _) (hΞ i) hp hh q hq hq₁ n
  unfold crossoverBulkOrdinaryIntactAngularWeight
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => by unfold crossoverBulkOrdinaryAngularSiteWeight; positivity) hSite) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp only [ψ, X, v]
  ring


set_option maxHeartbeats 3800000 in
theorem exists_crossoverBulkOrdinaryIntactAngularWeight_le_defect_precision (k : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (S : Finset (J[l])) (n : ℕ) (Y : J[l] → ComplexUnitary (F[k])) (x : J[l] → V[k]) {a c : ℝ} (q : ℝ),
      0≤q → q≤1 → 0 ≤ c → a ≤ c * (4 / Real.pi^2) →
      (∀ i ∉ S,
        let Ξ := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
        (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential (Complex.I • Ξ) ∧
          ginibreHilbertSchmidtSq Ξ ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm Ξ ≤ δ) →
      let I := crossoverPositiveRegularEdges S
      let D := Finset.univ \ I
      let Ξ i := crossoverCompactFrobeniusCoordinates (k + 1) (x i)
      let b (p : J[l] × K[k]) := if p.1 ∈ S then 0 else x p.1 (ginibreHermitianRealIndex (k + 1) p.2)
      crossoverBulkOrdinaryIntactAngularWeight D n q c Y ≤ Real.exp
        (-(n : ℝ) * (b ⬝ᵥ (crossoverPositiveDefectPrecision k q a S) *ᵥ b) +
          C * (n : ℝ) * (∑ i ∈ I, ((ginibreMatrixOperatorNorm (Ξ ((finRotate (l + 1)).symm i)))^4 +
            (ginibreMatrixOperatorNorm (Ξ i))^4)) -
          (c/2) * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i)) := by
  obtain ⟨δ, C, hδ, hC, H⟩ := exists_crossoverBulkOrdinaryIntactAngularWeight_le_pair_quartic k
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro l hL S n Y x a c q hq hq₁ hc ha hChart I D Ξ b
  classical
  let p := (finRotate (l + 1)).symm
  have hΞ (i : J[l]) : (Ξ i).IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates (x i)
  have hStep (i : J[l]) (hi : i ∉ S) :
      ginibreRingAngularIncrement Y i = ginibreHermitianExponential (Ξ i) (hΞ i) :=
    Subtype.ext (hChart i hi).1
  have hReg (i : J[l]) (hi : i ∉ D) : p i ∉ S ∧ i ∉ S := by
    have hI : i ∈ I := by simpa [D] using hi
    simpa only [I, p, crossoverPositiveRegularEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hI
  have hW := H hL D n q c hq hq₁ Y Ξ hΞ (fun i hi => by
    have ⟨hPrev, hHere⟩ := hReg i hi
    exact ⟨hStep (p i) hPrev, hStep i hHere, (hChart _ hPrev).2.2, (hChart _ hHere).2.2⟩)
  have hD : Finset.univ \ D = I := by ext i; simp [D]
  rw [hD] at hW
  have hPrec := crossoverBulkCompactDefectPrecision_form_le S Y x q hc ha
    (fun i hi => ⟨(hChart i hi).1, (hChart i hi).2.1⟩)
  change b ⬝ᵥ crossoverPositiveDefectPrecision k q a S *ᵥ b ≤
    (∑ i ∈ I, crossoverBulkAngularPairQuadratic q (Ξ (p i)) (Ξ i)) +
      (c/2) * ∑ i ∈ D, ginibreRingAngularGap Y i at hPrec
  refine hW.trans (Real.exp_le_exp.mpr ?_)
  have hWeighted := mul_le_mul_of_nonneg_left hPrec (Nat.cast_nonneg (α := ℝ) n)
  change -(n : ℝ) * (∑ i ∈ I, crossoverBulkAngularPairQuadratic q (Ξ (p i)) (Ξ i)) +
      C * (n : ℝ) * (∑ i ∈ I, (ginibreMatrixOperatorNorm (Ξ (p i))^4 + ginibreMatrixOperatorNorm (Ξ i)^4)) -
      c * (n : ℝ) * (∑ i ∈ D, ginibreRingAngularGap Y i) ≤ _
  nlinarith only [hWeighted]


end NHBandPoisson
