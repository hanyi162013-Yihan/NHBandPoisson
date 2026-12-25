module

public import NHBandPoisson.CrossoverBulkIntactAngularMass
public import NHBandPoisson.CrossoverBulkIntactRadialShift
public import NHBandPoisson.CrossoverCompactSpatialSectorSupport

/-! Angular step sectors control the size and trace of the shifted radial
variables, as well as the number of rows that require a native integral. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "J[" n "]" => Fin (n+1)

theorem card_crossoverCompactDamagedPairSet_le {n : ℕ} (D : Finset J[n]) :
    (crossoverCompactDamagedPairSet D).card≤2*D.card := by
  classical
  let e := finRotate (n+1)
  have h : crossoverCompactDamagedPairSet D⊆D.map e.toEmbedding∪D := by
    intro i hi
    rcases (mem_crossoverCompactDamagedPairSet D i).mp hi with hPrev | hHere
    · apply Finset.mem_union_left
      exact Finset.mem_map.mpr ⟨e.symm i,hPrev,e.apply_symm_apply i⟩
    · exact Finset.mem_union_right _ hHere
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans_eq (by
    rw [Finset.card_map,two_mul]))

theorem card_crossoverAngularRadiusDefectSites_le_of_step_sector {n k : ℕ}
    (Y : J[n]→U[k]) {r q : ℝ} (hr : 0≤r) (hq : q≤r^2)
    (D : Finset J[n]) (hD : ∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q) :
    (crossoverAngularRadiusDefectSites r Y).card≤2*D.card := by
  have h : crossoverCompactAngularDefectSet (r^2) (ginibreRingAngularIncrement Y)⊆D := by
    intro i hi
    by_contra hn
    have hEnergy : r^2≤ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
      simpa [crossoverCompactAngularDefectSet] using hi
    exact (not_le_of_gt (hD i hn)) (hq.trans hEnergy)
  exact (Finset.card_le_card (crossoverAngularRadiusDefectSites_subset_crossoverCompactDamagedPairSet
    Y hr h)).trans (card_crossoverCompactDamagedPairSet_le D)

set_option maxHeartbeats 6500000 in
theorem exists_crossoverBulk_radialShift_bounds_on_step_sector (k : ℕ) {s : ℝ} (hs : 0<s) :
    ∃ q ρ₀ C : ℝ, 0<q ∧ 0<ρ₀ ∧ 0<C ∧
      ∀ {n : ℕ},3≤n+1 → ∀ (a : ℂ) (z : Fin (k+1)→ℂ) (Y : J[n]→U[k])
      (D : Finset J[n]), ‖a‖≤1 → (∀ j,‖z j‖≤1) →
      (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q) →
      ∀ ρ : ℝ,0≤ρ → ρ≤ρ₀ → (∀ j,‖z j-a‖≤ρ) →
      let shift (i : J[n]) := ginibreRingRadialShift z Y i-‖a‖^2 • (1:M[k])
      ∀ i∉crossoverCompactDamagedPairSet D,
        IsUnit (ginibreRingAngularLower Y i).det ∧ ‖shift i‖≤s/2 ∧
        ‖shift i‖^2≤C*(ginibreRingAngularGap Y i+ρ^2) ∧
        |(shift i).trace.re|≤C*(ginibreRingAngularGap Y i+ρ) := by
  obtain ⟨r,B,hr,hB,HShift⟩ := exists_crossoverBulk_intactPair_radialShift_bounds (Nat.succ_pos k)
  let ρ₀ := s/(4*B)
  have hρ₀ : 0<ρ₀ := div_pos hs (by positivity)
  obtain ⟨q,hq,readout,_,HLog⟩ := exists_crossoverBulk_smallStep_log k (lt_min hr hρ₀)
  let T := ((k+1:ℝ)*(Real.pi/2))^2
  let C := (1+T)*(1+B+2*B^2)
  have hT : 0≤T := sq_nonneg _
  refine ⟨q,ρ₀,C,hq,hρ₀,by unfold C; positivity,?_⟩
  intro n hN a z Y D ha hz hq' ρ hρ hρ' hOff shift i hi
  let p := (finRotate (n+1)).symm i
  let u (j : J[n]) := ginibreRingAngularIncrement Y j
  let x (j : J[n]) := crossoverCompactFrobeniusCoordinates (k+1) (readout (u j))
  have hp : p∉D := fun h ↦ hi ((mem_crossoverCompactDamagedPairSet D i).mpr (Or.inl h))
  have hh : i∉D := fun h ↦ hi ((mem_crossoverCompactDamagedPairSet D i).mpr (Or.inr h))
  have hl (j : J[n]) (hj : j∉D) := HLog (u j) (hq' j hj)
  have hHerm (j : J[n]) : (x j).IsHermitian := isHermitian_crossoverCompactFrobeniusCoordinates _
  have he (j : J[n]) (hj : j∉D) :
      u j=ginibreHermitianExponential (x j) (hHerm j) := Subtype.ext (hl j hj).1
  let v := max (ginibreMatrixOperatorNorm (x p)) (ginibreMatrixOperatorNorm (x i))
  have hv : v≤min r ρ₀ := max_le (hl p hp).2.2 (hl i hh).2.2
  have hv₀ : 0≤v := by
    open scoped Matrix.Norms.Operator in
      exact (norm_nonneg (x p)).trans (le_max_left _ _)
  have hX (j : J[n]) (hj : j∉D) :
      ginibreMatrixOperatorNorm (x j)^2≤T*ginibreAngularStepEnergy (u j) := by
    have hNonneg : 0≤ginibreMatrixOperatorNorm (x j) := by
      rw [ginibreMatrixOperatorNorm_eq]
      exact NNReal.coe_nonneg _
    have h := pow_le_pow_left₀ hNonneg (ginibreMatrixOperatorNorm_le_hilbertSchmidt (x j)) 2
    rw [mul_pow,Real.sq_sqrt (ginibreHilbertSchmidtSq_nonneg' _)] at h
    refine h.trans ?_
    have hHS := ginibreHilbertSchmidtSq_le_angularStepEnergy (x j) (hHerm j) (u j)
      (hl j hj).1 (hl j hj).2.1
    calc
      _ ≤ ((k+1:ℕ):ℝ)^2*((Real.pi/2)^2*ginibreAngularStepEnergy (u j)) :=
        mul_le_mul_of_nonneg_left hHS (sq_nonneg _)
      _ = _ := by simp only [T,Nat.cast_add,Nat.cast_one]; ring
  have hGap : v^2≤T*ginibreRingAngularGap Y i := by
    rw [ginibreRingAngularGap_eq_energies,mul_add]
    rcases le_total (ginibreMatrixOperatorNorm (x p)) (ginibreMatrixOperatorNorm (x i)) with h | h
    · unfold v
      rw [max_eq_right h]
      exact (hX i hh).trans (le_add_of_nonneg_left (mul_nonneg hT (ginibreAngularStepEnergy_nonneg _)))
    · unfold v
      rw [max_eq_left h]
      exact (hX p hp).trans (le_add_of_nonneg_right (mul_nonneg hT (ginibreAngularStepEnergy_nonneg _)))
  have hGap₀ : 0≤ginibreRingAngularGap Y i := (ginibreRingAngularGap_range Y i).1
  obtain ⟨hUnit,hNrm,hTrace⟩ := HShift hN a z Y i (x p) (x i) (hHerm p) (hHerm i)
    ha hz ρ hρ hOff (he p hp) (he i hh) (hv.trans (min_le_left _ _))
  change ‖shift i‖≤B*(v+ρ) at hNrm
  change |(shift i).trace.re|≤B*(v^2+ρ) at hTrace
  refine ⟨hUnit,?_,?_,?_⟩
  · refine hNrm.trans ?_
    have hV := hv.trans (min_le_right _ _)
    have hMul := mul_le_mul_of_nonneg_left (add_le_add hV hρ') hB.le
    have hEq : B*(ρ₀+ρ₀)=s/2 := by unfold ρ₀; field_simp [hB.ne']; norm_num
    exact hMul.trans_eq hEq
  · have hS := pow_le_pow_left₀ (norm_nonneg _) hNrm 2
    have hTerm := mul_le_mul_of_nonneg_left hGap (show 0≤2*B^2 by positivity)
    have hYoung := mul_nonneg (sq_nonneg B) (sq_nonneg (v-ρ))
    have hCG : 2*B^2*T≤C := by unfold C; nlinarith only [hT,hB,mul_nonneg hT hB.le]
    have hCR : 2*B^2≤C := by
      unfold C
      nlinarith only [hT,hB,mul_nonneg hT hB.le,mul_nonneg hT (sq_nonneg B)]
    have h₁ := mul_le_mul_of_nonneg_right hCG hGap₀
    have h₂ := mul_le_mul_of_nonneg_right hCR (sq_nonneg ρ)
    nlinarith only [hS,hYoung,hTerm,h₁,h₂]
  · have hTerm := mul_le_mul_of_nonneg_left hGap hB.le
    have hCG : B*T≤C := by unfold C; nlinarith only [hT,hB,mul_nonneg hT (sq_nonneg B)]
    have hCR : B≤C := by
      unfold C
      nlinarith only [hT,hB,mul_nonneg hT hB.le,mul_nonneg hT (sq_nonneg B)]
    have h₁ := mul_le_mul_of_nonneg_right hCG hGap₀
    have h₂ := mul_le_mul_of_nonneg_right hCR hρ
    nlinarith only [hTrace,hTerm,h₁,h₂]

end NHBandPoisson
