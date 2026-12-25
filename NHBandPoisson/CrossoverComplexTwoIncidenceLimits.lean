module

public import NHBandPoisson.CrossoverComplexCubicProbability
public import NHBandPoisson.CrossoverCubicHybridStandardizedReadout
public import NHBandPoisson.CrossoverTwoIncidenceDriverLimits

/-! The real regression estimates apply to the actual oriented
complex monomials in the hybrid frame. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

theorem abs_sum_div_mul_three_unitSigns {J : Type*} [Fintype J]
    (s a b c : ℝ) (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1)
    (X Y Z : J → ℝ) :
    |(∑ j, (a * X j) * (b * Y j) * (c * Z j)) / s| = |(∑ j, Z j * X j * Y j) / s| := by
  have h (j : J) : (a * X j) * (b * Y j) * (c * Z j) =
      (a * b * c) * (Z j * X j * Y j) := by ring
  simp only [h]
  rw [← Finset.mul_sum, mul_div_assoc, abs_mul, abs_mul (a * b), abs_mul a, ha, hb, hc]
  simp only [one_mul]

set_option maxHeartbeats 19500000 in
theorem tendsto_measure_crossoverComplexTwoIncidenceCorrections
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e : ∀ i, J[n i] → J[n i]) (f : ∀ i, Equiv.Perm J[n i]) (g : ∀ i, J[n i] → J[n i])
    (b c : Fin k) (a₀ a₁ a₂ : GinibreHermitianComponent (k + 1 + m))
    (ha₀ : crossoverFrameComplexComponentShear a₀ = some (crossoverFrameDriverShearEntry k b m))
    (ha₁ : crossoverFrameComplexComponentShear a₁ = some (crossoverFrameDriverShearEntry k c m))
    (ha₂ : crossoverFrameComplexComponentShearRow a₂ ≠ some (⟨k, by omega⟩ : Fin (k + 1 + m)))
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let s (i : ℕ) := Real.sqrt (W i)
    let V (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (cutoff : ℕ) (a : GinibreHermitianComponent (k + 1 + m)) :=
      crossoverStandardizedDriverHybridComponent (K i) (s i) cutoff p j a
    let X (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) :=
      V i p (e i j) (k + 1) a₀ - V i p (e i j) k a₀
    let Y (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (f i j) k a₁
    let Y' (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) :=
      V i p (f i j) (k + 1) a₁ - V i p (f i j) k a₁
    let Z (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (g i j) k a₂
    let Λ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m)
    Tendsto (fun i ↦ Λ i {p | ε ≤ ‖(∑ j, X i p j * Y i p j * Z i p j) / (s i : ℂ)‖}) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ Λ i {p | ε ≤ ‖(∑ j, X i p j * Y' i p j * Z i p j) / (s i : ℂ)‖}) atTop (𝓝 0) := by
  intro K s V X Y Y' Z Λ
  let S (i : ℕ) := crossoverFrameCurrentShearSplit (n i) k m
  let R (i : ℕ) (p : P[n i,k+1+m]) := crossoverFrameOtherFrozenDriverReadout (K i) (S i p).1
  let A (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (a : Fin k) (d : Fin 2) :=
    crossoverCoupledShearSiteCorrection (K i) (R i p).2 (R i p).1 (s i) (S i p).2 j (a, d)
  let B (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :=
    s i * crossoverUnrestrictedShearComponents (S i p).2 (c, d) j
  let C (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :=
    crossoverOutsideShearCoordinate (K i) (s i) j a₂ d (S i p).1
  let τ (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2) := crossoverFrameShearOrientationSign a d
  have hτ (a : GinibreHermitianComponent (k + 1 + m)) (d : Fin 2) : |τ a d| = 1 :=
    abs_crossoverFrameShearOrientationSign a d
  have hX (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :
      crossoverComplexRealPart d (X i p j) = -τ a₀ d * A i p (e i j) b d :=
    (crossoverStandardizedDriverHybridComponent_current_readouts (K i) (s i) p (e i j) b a₀ ha₀ d).2
  have hY (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :
      crossoverComplexRealPart d (Y i p j) = τ a₁ d * B i p (f i j) d :=
    (crossoverStandardizedDriverHybridComponent_current_readouts (K i) (s i) p (f i j) c a₁ ha₁ d).1
  have hY' (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :
      crossoverComplexRealPart d (Y' i p j) = -τ a₁ d * A i p (f i j) c d :=
    (crossoverStandardizedDriverHybridComponent_current_readouts (K i) (s i) p (f i j) c a₁ ha₁ d).2
  have hZ (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (d : Fin 2) :
      crossoverComplexRealPart d (Z i p j) = C i p (g i j) d :=
    (crossoverStandardizedDriverHybridComponent_outside_readout (K i) (s i) p (g i j) a₂ d ha₂).2
  have hS (i : ℕ) : 0 < s i := Real.sqrt_pos.mpr (hW i)
  constructor
  · apply tendsto_measure_crossoverComplexCubicProduct Λ s hS X Y Z _ hε
    intro d₀ d₁ d₂ ζ hζ
    have hL := (tendsto_measure_crossoverTwoIncidenceCorrections_driverLaw hδ hδ' hk m n q W
      hq hBulk hW hWide hn hWidth e f g (b, d₀) (c, d₁) a₂ d₂ hζ).1
    refine hL.congr' (Eventually.of_forall fun i ↦ ?_)
    apply congrArg (Λ i)
    ext p
    simp only [Set.mem_ofPred_eq]
    change (ζ ≤ |(∑ j, C i p (g i j) d₂ * A i p (e i j) b d₀ * B i p (f i j) d₁) / s i|) ↔ _
    simp_rw [hX, hY, hZ]
    rw [show (∑ j, (-τ a₀ d₀ * A i p (e i j) b d₀) * (τ a₁ d₁ * B i p (f i j) d₁) * C i p (g i j) d₂) =
      ∑ j, (-τ a₀ d₀ * A i p (e i j) b d₀) * (τ a₁ d₁ * B i p (f i j) d₁) * (1 * C i p (g i j) d₂)
      by simp only [one_mul]]
    rw [abs_sum_div_mul_three_unitSigns _ _ _ _ (by rw [abs_neg, hτ]) (hτ _ _) (abs_one)]
  · apply tendsto_measure_crossoverComplexCubicProduct Λ s hS X Y' Z _ hε
    intro d₀ d₁ d₂ ζ hζ
    have hL := (tendsto_measure_crossoverTwoIncidenceCorrections_driverLaw hδ hδ' hk m n q W
      hq hBulk hW hWide hn hWidth e f g (b, d₀) (c, d₁) a₂ d₂ hζ).2
    refine hL.congr' (Eventually.of_forall fun i ↦ ?_)
    apply congrArg (Λ i)
    ext p
    simp only [Set.mem_ofPred_eq]
    change (ζ ≤ |(∑ j, C i p (g i j) d₂ * A i p (e i j) b d₀ * A i p (f i j) c d₁) / s i|) ↔ _
    simp_rw [hX, hY', hZ]
    rw [show (∑ j, (-τ a₀ d₀ * A i p (e i j) b d₀) * (-τ a₁ d₁ * A i p (f i j) c d₁) * C i p (g i j) d₂) =
      ∑ j, (-τ a₀ d₀ * A i p (e i j) b d₀) * (-τ a₁ d₁ * A i p (f i j) c d₁) * (1 * C i p (g i j) d₂)
      by simp only [one_mul]]
    rw [abs_sum_div_mul_three_unitSigns _ _ _ _ (by rw [abs_neg, hτ]) (by rw [abs_neg, hτ]) (abs_one)]

end NHBandPoisson
