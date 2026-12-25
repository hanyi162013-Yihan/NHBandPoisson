module

public import NHBandPoisson.CrossoverCompactDefectAngularAllocation
public import NHBandPoisson.CrossoverCompactAngularEnergyCharge
public import NHBandPoisson.CrossoverCompactDefectQuarticMoment
public import NHBandPoisson.CrossoverCompactClosedSectorCoordinates
public import NHBandPoisson.CrossoverPositiveDefectCompletion

/-! On a specified closed defect sector the angular weight separates
into the retained Gaussian weight and the damaged Haar step factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory WithLp Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k + 1))
local notation "K[" k "]" => GinibreHermitianComponent (k + 1)
local notation "V[" k "]" => (Fin (k + 1) × Fin (k + 1) → ℝ)

def crossoverCompactClosedDefectSector {n k : ℕ} (D : Finset (Fin (n + 1))) (q : ℝ) :
    Set (Fin n → U[k]) :=
  {x | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (ginibreClosedIncrements x i)}

noncomputable def crossoverCompactClosedDefectAngularWeight {n k : ℕ}
    (D : Finset (Fin (n + 1))) (W : ℕ) (c q : ℝ) (x : Fin n → U[k]) : ℝ≥0∞ :=
  (crossoverCompactClosedDefectSector D q).indicator
    (fun y => ENNReal.ofReal (crossoverOrdinaryIntactAngularWeight
      (Finset.univ \ crossoverPositiveRegularEdges D) W c
      (ginibreClosedHeightReadout (1 : U[k]) (ginibreClosedIncrements y)))) x

def crossoverCompactClosedAngularCutSector {n k : ℕ} (D : Finset (Fin (n+1)))
    (q : ℝ) (δ : Fin (n+1) → ℝ) : Set (Fin n → U[k]) :=
  {x | (∀ i ∉ D, ginibreAngularStepEnergy (ginibreClosedIncrements x i) < q) ∧
    (∀ i ∈ D, δ i ≤ ginibreAngularStepEnergy (ginibreClosedIncrements x i))}

noncomputable def crossoverCompactClosedAngularCutWeight {n k : ℕ}
    (D : Finset (Fin (n+1))) (W : ℕ) (c q B : ℝ) (δ : Fin (n+1) → ℝ)
    (x : Fin n → U[k]) : ℝ≥0∞ :=
  (crossoverCompactClosedAngularCutSector D q δ).indicator
    (fun y =>
      let Y := ginibreClosedHeightReadout (1 : U[k]) (ginibreClosedIncrements y)
      ENNReal.ofReal (crossoverOrdinaryIntactAngularWeight (Finset.univ \ crossoverPositiveRegularEdges D) W c Y *
        Real.exp (B * ∑ i, ginibreRingAngularGap Y i))) x

theorem crossoverCompactClosedAngularCutSector_const {n k : ℕ} (D : Finset (Fin (n+1))) (q : ℝ) :
    crossoverCompactClosedAngularCutSector (k := k) D q (fun _ => q) = crossoverCompactClosedDefectSector D q := by
  ext x
  constructor
  · rintro ⟨hGood,hBad⟩ i
    exact ⟨hBad i, fun hi => Classical.byContradiction fun hm => (not_le_of_gt (hGood i hm)) hi⟩
  · intro h
    exact ⟨fun i hi => lt_of_not_ge fun hE => hi ((h i).mpr hE), fun i hi => (h i).mp hi⟩

theorem crossoverCompactClosedAngularCutWeight_const_zero {n k : ℕ}
    (D : Finset (Fin (n+1))) (W : ℕ) (c q : ℝ) (x : Fin n → U[k]) :
    crossoverCompactClosedAngularCutWeight D W c q 0 (fun _ => q) x =
      crossoverCompactClosedDefectAngularWeight D W c q x := by
  simp only [crossoverCompactClosedAngularCutWeight, crossoverCompactClosedAngularCutSector_const,
    zero_mul, Real.exp_zero, mul_one, crossoverCompactClosedDefectAngularWeight]

set_option maxHeartbeats 7500000 in
theorem exists_crossoverCompactClosedAngularCutWeight_le {k : ℕ} :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n + 1 →
      ∀ (D : Finset (Fin (n + 1))) (hD : Fin.last n ∈ D) (W : ℕ)
        {a c q ε B t : ℝ}, 0 ≤ c → a ≤ c * (4 / Real.pi^2) →
        0 ≤ B → 0 ≤ t → t + 2*B ≤ c*W → ∀ (δ : Fin (n+1) → ℝ),
      ∀ (x : Fin n → U[k])
        (z : {i : Fin (n+1) // i ∉ D} → V[k]),
      x ∈ crossoverCompactClosedAngularCutSector D q δ →
      (∀ i : {i : Fin (n+1) // i ∉ D},
        let X := crossoverCompactFrobeniusCoordinates (k + 1) (z i)
        (x (crossoverCompactClosedFreeGoodIndex D hD i)).val = ginibreMatrixExponential (Complex.I • X) ∧
        ginibreHilbertSchmidtSq X ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm X ≤ d ∧
        ∀ p, |z i p| ≤ ε) →
      let b := crossoverPositiveDefectZeroExtend D (fun i p => z i (ginibreHermitianRealIndex (k + 1) p))
      let A := crossoverPositiveDefectPrecision k 0 a D
      crossoverCompactClosedAngularCutWeight D W c q B δ x ≤
        ENNReal.ofReal (Real.exp (-t * δ (Fin.last n))) *
        (∏ i : D.erase (Fin.last n), crossoverCompactDamagedStep (k+1) t (δ i.val)
          (x (crossoverCompactClosedFreeBadIndex D i))) *
        ENNReal.ofReal (Real.exp (-(W : ℝ) * (b ⬝ᵥ A *ᵥ b) +
          C * (W : ℝ) * crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 b) +
          2*B*(∑ p, (b p)^2))) := by
  obtain ⟨d,C₀,hd,hC₀,H⟩ := exists_crossoverOrdinaryIntactAngularWeight_le_defect_precision k
  let C := C₀ * (2 * (k + 1 : ℝ)^6)
  refine ⟨d,C,hd,by unfold C; positivity,?_⟩
  intro n hL D hD W a c q ε B t hc ha hB ht hRate δ x z hx hChart b A
  classical
  let Γ := ginibreClosedIncrements x
  let Y := ginibreClosedHeightReadout (1 : U[k]) Γ
  let I := crossoverPositiveRegularEdges D
  let S := Finset.univ \ I
  let X (i : Fin (n+1)) : V[k] := if hi : i ∉ D then z ⟨i,hi⟩ else 0
  let Ξ (i : Fin (n+1)) := crossoverCompactFrobeniusCoordinates (k+1) (X i)
  let Q := crossoverSourcePositiveDefectClippedQuartic (k := k) (n := n+1) ε
  have hΓ (i : Fin (n+1)) : ginibreRingAngularIncrement Y i = Γ i :=
    congrFun (ginibreCyclicHeightIncrements_readout (1 : U[k]) Γ (ginibreOrderedFinProduct_closedIncrements x)) i
  have hGood (i : Fin (n+1)) (hi : i ∉ D) :
      Γ i = x (crossoverCompactClosedFreeGoodIndex D hD ⟨i,hi⟩) := by
    have he : (crossoverCompactClosedFreeGoodIndex D hD ⟨i,hi⟩).castSucc = i := Fin.ext rfl
    conv_lhs => rw [← he]
    exact Fin.snoc_castSucc _ _ _
  have hBad (i : D.erase (Fin.last n)) : Γ i.val = x (crossoverCompactClosedFreeBadIndex D i) := by
    have he : (crossoverCompactClosedFreeBadIndex D i).castSucc = i.val := Fin.ext rfl
    conv_lhs => rw [← he]
    exact Fin.snoc_castSucc _ _ _
  have hX (i) (hi : i ∉ D) : X i = z ⟨i,hi⟩ := dite_eq_left hi
  have hReg (i) (hi : i ∉ D) :
      (ginibreRingAngularIncrement Y i).val = ginibreMatrixExponential (Complex.I • Ξ i) ∧
      ginibreHilbertSchmidtSq (Ξ i) ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm (Ξ i) ≤ d := by
    rw [hΓ, hGood i hi]
    dsimp only [Ξ]
    rw [hX i hi]
    exact ⟨(hChart ⟨i,hi⟩).1, (hChart ⟨i,hi⟩).2.1, (hChart ⟨i,hi⟩).2.2.1⟩
  have hb : (fun p : Fin (n+1) × K[k] => if p.1 ∈ D then 0
      else X p.1 (ginibreHermitianRealIndex (k+1) p.2)) = b := by
    funext p
    by_cases hp : p.1 ∈ D
    · rw [ite_eq_left hp]
      change 0 = if h : p.1 ∈ D then 0 else z ⟨p.1,h⟩ (ginibreHermitianRealIndex (k+1) p.2)
      rw [dite_eq_left hp]
    · rw [ite_eq_right hp, hX p.1 hp]
      change _ = if h : p.1 ∈ D then 0 else z ⟨p.1,h⟩ (ginibreHermitianRealIndex (k+1) p.2)
      rw [dite_eq_right hp]
  have hAngular := H hL D W Y X hc ha hReg
  dsimp only at hAngular
  rw [hb] at hAngular
  have hQuartic := sum_crossoverCompactDefect_regular_quartic_le D X
    (fun i hi p => by rw [hX i hi]; exact (hChart ⟨i,hi⟩).2.2.2 p)
  dsimp only at hQuartic
  rw [hb] at hQuartic
  let v := -(W : ℝ) * (b ⬝ᵥ A *ᵥ b) + C * (W : ℝ) * Q (toLp 2 b)
  have hEnvelope : crossoverOrdinaryIntactAngularWeight S W c Y ≤
      Real.exp v * Real.exp (-((c * W)/2) * (∑ i ∈ S, ginibreRingAngularGap Y i)) := by
    refine hAngular.trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hQuartic (show 0 ≤ C₀ * (W : ℝ) by positivity)
    change -(W : ℝ) * (b ⬝ᵥ A *ᵥ b) +
      C₀ * (W : ℝ) * (∑ i ∈ I, ((ginibreMatrixOperatorNorm (Ξ ((finRotate (n+1)).symm i)))^4 +
        (ginibreMatrixOperatorNorm (Ξ i))^4)) -
      c/2 * (W : ℝ) * (∑ i ∈ S, ginibreRingAngularGap Y i) ≤ _
    unfold v C
    nlinarith only [h]
  have hDamaged : Real.exp (-((c * W)/2) * (∑ i ∈ S, ginibreRingAngularGap Y i)) ≤
      ∏ i ∈ D, Real.exp (-(c*W) * ginibreAngularStepEnergy (Γ i)) := by
    have h := exp_neg_damaged_pairs_le_prod_angularStepEnergy D Y (show 0 ≤ c * (W : ℝ) by positivity)
    simpa only [hΓ, S, I] using h
  have hCharge := sum_ginibreRingAngularGap_le_removed_energy_add_retained_sq D Y z
    (fun i => by rw [hΓ, hGood i.val i.property]; exact (hChart i).1)
    (fun i => (hChart i).2.1)
  change (∑ i, ginibreRingAngularGap Y i) ≤
    2*(∑ i ∈ D, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) +
      2*(∑ p, (b p)^2) at hCharge
  simp_rw [hΓ] at hCharge
  let m := ∑ i ∈ D, ginibreAngularStepEnergy (Γ i)
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => ginibreAngularStepEnergy_nonneg _
  have hFull : crossoverOrdinaryIntactAngularWeight S W c Y *
      Real.exp (B * ∑ i, ginibreRingAngularGap Y i) ≤
      Real.exp (v + 2*B*(∑ p, (b p)^2)) *
        (∏ i ∈ D, Real.exp (-t * ginibreAngularStepEnergy (Γ i))) := by
    calc
      _ ≤ (Real.exp v * (∏ i ∈ D, Real.exp (-(c*W) * ginibreAngularStepEnergy (Γ i)))) *
          Real.exp (B * ∑ i, ginibreRingAngularGap Y i) :=
        mul_le_mul_of_nonneg_right
          (hEnvelope.trans (mul_le_mul_of_nonneg_left hDamaged (Real.exp_nonneg _))) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_sum, ← Finset.mul_sum,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change v + -(c*W)*m + B*(∑ i, ginibreRingAngularGap Y i) ≤
          v + 2*B*(∑ p, (b p)^2) + -t*m
        have hB' := mul_le_mul_of_nonneg_left hCharge hB
        have ht' := mul_le_mul_of_nonneg_right hRate hm
        nlinarith only [hB',ht']
  have hDamagedProd :
      ENNReal.ofReal (∏ i ∈ D, Real.exp (-t * ginibreAngularStepEnergy (Γ i))) ≤
        ENNReal.ofReal (Real.exp (-t * δ (Fin.last n))) *
        (∏ i : D.erase (Fin.last n), crossoverCompactDamagedStep (k+1) t (δ i.val)
          (x (crossoverCompactClosedFreeBadIndex D i))) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← Finset.prod_erase_mul _ _ hD, mul_comm, ← Finset.prod_attach]
    apply mul_le_mul'
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hx.2 (Fin.last n) hD) (neg_nonpos.mpr ht)))
    · apply Finset.prod_le_prod
      intro i _
      have hi := hx.2 i.val (Finset.mem_erase.mp i.property).2
      rw [← hBad i]
      have hMem : Γ i.val ∈ {u : U[k] | δ i.val ≤ ginibreAngularStepEnergy u} := hi
      rw [crossoverCompactDamagedStep, indicator_of_mem hMem]
      exact le_rfl
  rw [crossoverCompactClosedAngularCutWeight, indicator_of_mem hx]
  refine (ENNReal.ofReal_le_ofReal hFull).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul' hDamagedProd le_rfl

set_option maxHeartbeats 6700000 in
theorem exists_crossoverCompactClosedDefectAngularWeight_le {k : ℕ} :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n + 1 →
      ∀ (D : Finset (Fin (n + 1))) (hD : Fin.last n ∈ D) (W : ℕ)
        {a c q ε : ℝ}, 0 ≤ c → a ≤ c * (4 / Real.pi^2) →
      ∀ (x : Fin n → U[k])
        (z : {i : Fin (n+1) // i ∉ D} → V[k]),
      x ∈ crossoverCompactClosedDefectSector D q →
      (∀ i : {i : Fin (n+1) // i ∉ D},
        let X := crossoverCompactFrobeniusCoordinates (k + 1) (z i)
        (x (crossoverCompactClosedFreeGoodIndex D hD i)).val = ginibreMatrixExponential (Complex.I • X) ∧
        ginibreHilbertSchmidtSq X ≤ Real.pi^2 ∧ ginibreMatrixOperatorNorm X ≤ d ∧
        ∀ p, |z i p| ≤ ε) →
      let b := crossoverPositiveDefectZeroExtend D (fun i p => z i (ginibreHermitianRealIndex (k + 1) p))
      let A := crossoverPositiveDefectPrecision k 0 a D
      crossoverCompactClosedDefectAngularWeight D W c q x ≤
        ENNReal.ofReal (Real.exp (-c * (W : ℝ) * q)) *
        (∏ i : D.erase (Fin.last n), crossoverCompactDamagedStep (k+1) (c*W) q
          (x (crossoverCompactClosedFreeBadIndex D i))) *
        ENNReal.ofReal (Real.exp (-(W : ℝ) * (b ⬝ᵥ A *ᵥ b) +
          C * (W : ℝ) * crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 b))) := by
  obtain ⟨d,C,hd,hC,H⟩ := exists_crossoverCompactClosedAngularCutWeight_le (k := k)
  refine ⟨d,C,hd,hC,?_⟩
  intro n hL D hD W a c q ε hc ha x z hx hChart
  have hx' : x ∈ crossoverCompactClosedAngularCutSector D q (fun _ => q) := by
    rwa [crossoverCompactClosedAngularCutSector_const]
  have h := H hL D hD W hc ha (B := 0) le_rfl (t := c*W) (by positivity) (by simp)
    (fun _ => q) x z hx' hChart
  simpa only [crossoverCompactClosedAngularCutWeight_const_zero, mul_zero, zero_mul, add_zero,
    neg_mul] using h

end NHBandPoisson
