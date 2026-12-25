module

public import NHBandPoisson.CrossoverCubicHybridHigherReadout
public import NHBandPoisson.CrossoverComplexTwoIncidenceLimits
public import NHBandPoisson.CrossoverHigherRowDriverLimit

/-! The entire one-incidence complex monomial switch vanishes at
the higher row's rank, with all three factors taken from the frame. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

set_option maxHeartbeats 16500000 in
theorem tendsto_measure_crossoverHigherTopMonomialSwitch
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e : ∀ i, J[n i] → J[n i]) (f g : ∀ i, Equiv.Perm J[n i])
    (b : Fin k) (c d : Fin (k + 1 + m)) (hcd : c ≠ d)
    (a₀ a₁ a₂ : GinibreHermitianComponent (k + 1 + m + 1))
    (ha₀ : crossoverFrameComplexComponentShear a₀ = some (crossoverFrameDriverShearEntry k b (m + 1)))
    (ha₁ : crossoverFrameComplexComponentShear a₁ = some (hermitianLastUpperEntry c))
    (ha₂ : crossoverFrameComplexComponentShear a₂ = some (hermitianLastUpperEntry d))
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let s (i : ℕ) := Real.sqrt (W i)
    let V (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) (cutoff : ℕ)
        (a : GinibreHermitianComponent (k + 1 + m + 1)) :=
      crossoverStandardizedDriverHybridComponent (K i) (s i) cutoff p j a
    let R (i : ℕ) (p : P[n i,k+1+m+1]) (cutoff : ℕ) :=
      ∑ j, V i p (e i j) cutoff a₀ * V i p (f i j) cutoff a₁ * V i p (g i j) cutoff a₂
    let Λ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m + 1)
    Tendsto (fun i ↦ Λ i {p | ε ≤ ‖(R i p (k + 1) - R i p k) / (s i : ℂ)‖}) atTop (𝓝 0) := by
  intro K s V R Λ
  let H (i : ℕ) := crossoverHierarchicalFrameHigherDriverReadout (n i) k m (K i)
  let X (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) := V i p (e i j) (k + 1) a₀ - V i p (e i j) k a₀
  let Y (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) := V i p (f i j) k a₁
  let Z (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) := V i p (g i j) k a₂
  let row : Fin (k + 1 + (m + 1)) := ⟨k, by omega⟩
  have hOutside (a : GinibreHermitianComponent (k + 1 + m + 1)) (b : Fin (k + 1 + m))
      (ha : crossoverFrameComplexComponentShear a = some (hermitianLastUpperEntry b)) :
      crossoverFrameComplexComponentShearRow a ≠ some row := by
    unfold crossoverFrameComplexComponentShearRow
    rw [ha, Option.map_some]
    intro h
    have he := congrArg Fin.val (Option.some.inj h)
    change k + 1 + m = k at he
    omega
  have hEq (i : ℕ) (p : P[n i,k+1+m+1]) :
      R i p (k + 1) - R i p k = ∑ j, X i p j * Y i p j * Z i p j := by
    have hY (j : J[n i]) : V i p (f i j) (k + 1) a₁ = Y i p j :=
      (crossoverStandardizedDriverHybridComponent_outside_readout (k := k) (m := m + 1) (K i) (s i) p (f i j) a₁ 0
        (hOutside a₁ c ha₁)).1
    have hZ (j : J[n i]) : V i p (g i j) (k + 1) a₂ = Z i p j :=
      (crossoverStandardizedDriverHybridComponent_outside_readout (k := k) (m := m + 1) (K i) (s i) p (g i j) a₂ 0
        (hOutside a₂ d ha₂)).1
    unfold R
    simp only [hY, hZ]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by unfold X Y Z; ring
  simp_rw [hEq]
  apply tendsto_measure_crossoverComplexCubicProduct Λ s (fun i ↦ Real.sqrt_pos.mpr (hW i)) X Y Z _ hε
  intro t₀ t₁ t₂ ζ hζ
  let A (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :=
    crossoverCoupledShearSiteCorrection (K i) (H i p).1.2 (H i p).1.1 (s i) (H i p).2.1 (e i j) (b, t₀)
  let B (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :=
    s i * crossoverUnrestrictedShearComponents (H i p).2.2 (c, t₁) (f i j)
  let C (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :=
    s i * crossoverUnrestrictedShearComponents (H i p).2.2 (d, t₂) (g i j)
  let α := -crossoverFrameShearOrientationSign a₀ t₀
  let β := crossoverFrameShearOrientationSign a₁ t₁
  let γ := crossoverFrameShearOrientationSign a₂ t₂
  have hα : |α| = 1 := by unfold α; rw [abs_neg, abs_crossoverFrameShearOrientationSign]
  have hβ : |β| = 1 := abs_crossoverFrameShearOrientationSign _ _
  have hγ : |γ| = 1 := abs_crossoverFrameShearOrientationSign _ _
  have hX (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :
      crossoverComplexRealPart t₀ (X i p j) = α * A i p j :=
    crossoverStandardizedDriverHybridComponent_current_higherSplit_real (K i) (s i) p (e i j) b a₀ ha₀ t₀
  have hY (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :
      crossoverComplexRealPart t₁ (Y i p j) = β * B i p j :=
    crossoverStandardizedDriverHybridComponent_higherTop_real (K i) (s i) p (f i j) c a₁ ha₁ t₁
  have hZ (i : ℕ) (p : P[n i,k+1+m+1]) (j : J[n i]) :
      crossoverComplexRealPart t₂ (Z i p j) = γ * C i p j :=
    crossoverStandardizedDriverHybridComponent_higherTop_real (K i) (s i) p (g i j) d a₂ ha₂ t₂
  have zh : (c, t₁) ≠ (d, t₂) := fun he ↦ hcd (congrArg Prod.fst he)
  have hL := tendsto_measure_crossoverHigherRowCorrection_driverLaw hδ hδ' hk m n q W
    hq hBulk hW hWide hn hWidth e f g (b, t₀) (c, t₁) (d, t₂) zh hζ
  refine hL.congr' (Eventually.of_forall fun i ↦ ?_)
  apply congrArg (Λ i)
  ext p
  simp only [Set.mem_ofPred_eq]
  change (ζ ≤ |(∑ j, A i p j * (B i p j * C i p j)) / s i|) ↔ _
  simp_rw [hX, hY, hZ]
  rw [abs_sum_div_mul_three_unitSigns _ _ _ _ hα hβ hγ]
  have he : (∑ j, A i p j * (B i p j * C i p j)) = ∑ j, C i p j * A i p j * B i p j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [he]

end NHBandPoisson
