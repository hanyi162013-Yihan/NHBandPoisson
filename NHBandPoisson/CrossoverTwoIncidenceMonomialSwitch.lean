module

public import NHBandPoisson.CrossoverComplexTwoIncidenceLimits

/-! The full difference of a two-incidence complex monomial vanishes
when the corresponding row is switched in the hybrid frame. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "P[" n "," k "]" => CrossoverHierarchicalFrameDrivers n k

private theorem tendsto_measure_crossoverThreeComplexErrors
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    (A B C : ∀ i, Ω i → ℂ)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {p | ε ≤ ‖A i p‖}) atTop (𝓝 0))
    (hB : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {p | ε ≤ ‖B i p‖}) atTop (𝓝 0))
    (hC : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {p | ε ≤ ‖C i p‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {p | ε ≤ ‖A i p + B i p + C i p‖}) atTop (𝓝 0) := by
  let E (i : ℕ) (j : Fin 3) (p : Ω i) := ![‖A i p‖, ‖B i p‖, ‖C i p‖] j
  refine tendsto_measure_crossoverFiniteErrors μ (Finset.univ : Finset (Fin 3))
    (fun i p ↦ ‖A i p + B i p + C i p‖) E (Eventually.of_forall fun i p ↦ ?_) (fun j _ ↦ ?_) hε
  · rw [Fin.sum_univ_three]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  · fin_cases j
    · exact hA
    · exact hB
    · exact hC

set_option maxHeartbeats 15500000 in
theorem tendsto_measure_crossoverTwoIncidenceMonomialSwitch
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop) (hn : ∀ i, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e f : ∀ i, Equiv.Perm J[n i]) (g : ∀ i, J[n i] → J[n i])
    (b c : Fin k) (a₀ a₁ a₂ : GinibreHermitianComponent (k + 1 + m))
    (ha₀ : crossoverFrameComplexComponentShear a₀ = some (crossoverFrameDriverShearEntry k b m))
    (ha₁ : crossoverFrameComplexComponentShear a₁ = some (crossoverFrameDriverShearEntry k c m))
    (ha₂ : crossoverFrameComplexComponentShearRow a₂ ≠ some (⟨k, by omega⟩ : Fin (k + 1 + m)))
    {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let s (i : ℕ) := Real.sqrt (W i)
    let V (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) (cutoff : ℕ) (a : GinibreHermitianComponent (k + 1 + m)) :=
      crossoverStandardizedDriverHybridComponent (K i) (s i) cutoff p j a
    let R (i : ℕ) (p : P[n i,k+1+m]) (cutoff : ℕ) :=
      ∑ j, V i p (e i j) cutoff a₀ * V i p (f i j) cutoff a₁ * V i p (g i j) cutoff a₂
    let Λ (i : ℕ) := crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m)
    Tendsto (fun i ↦ Λ i {p | ε ≤ ‖(R i p (k + 1) - R i p k) / (s i : ℂ)‖}) atTop (𝓝 0) := by
  intro K s V R Λ
  let A (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (e i j) k a₀
  let B (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (f i j) k a₁
  let C (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (g i j) k a₂
  let D (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (e i j) (k + 1) a₀ - A i p j
  let E (i : ℕ) (p : P[n i,k+1+m]) (j : J[n i]) := V i p (f i j) (k + 1) a₁ - B i p j
  let F₁ (i : ℕ) (p : P[n i,k+1+m]) := (∑ j, D i p j * B i p j * C i p j) / (s i : ℂ)
  let F₂ (i : ℕ) (p : P[n i,k+1+m]) := (∑ j, E i p j * A i p j * C i p j) / (s i : ℂ)
  let F₃ (i : ℕ) (p : P[n i,k+1+m]) := (∑ j, D i p j * E i p j * C i p j) / (s i : ℂ)
  have h₁ (ζ : ℝ) (hζ : 0 < ζ) : Tendsto (fun i ↦ Λ i {p | ζ ≤ ‖F₁ i p‖}) atTop (𝓝 0) :=
    (tendsto_measure_crossoverComplexTwoIncidenceCorrections hδ hδ' hk m n q W hq hBulk hW hWide
      hn hWidth (fun i j ↦ e i j) f g b c a₀ a₁ a₂ ha₀ ha₁ ha₂ hζ).1
  have h₂ (ζ : ℝ) (hζ : 0 < ζ) : Tendsto (fun i ↦ Λ i {p | ζ ≤ ‖F₂ i p‖}) atTop (𝓝 0) :=
    (tendsto_measure_crossoverComplexTwoIncidenceCorrections hδ hδ' hk m n q W hq hBulk hW hWide
      hn hWidth (fun i j ↦ f i j) e g c b a₁ a₀ a₂ ha₁ ha₀ ha₂ hζ).1
  have h₃ (ζ : ℝ) (hζ : 0 < ζ) : Tendsto (fun i ↦ Λ i {p | ζ ≤ ‖F₃ i p‖}) atTop (𝓝 0) :=
    (tendsto_measure_crossoverComplexTwoIncidenceCorrections hδ hδ' hk m n q W hq hBulk hW hWide
      hn hWidth (fun i j ↦ e i j) f g b c a₀ a₁ a₂ ha₀ ha₁ ha₂ hζ).2
  have hEq (i : ℕ) (p : P[n i,k+1+m]) :
      (R i p (k + 1) - R i p k) / (s i : ℂ) = F₁ i p + F₂ i p + F₃ i p := by
    have hOutside (j : J[n i]) : V i p (g i j) (k + 1) a₂ = C i p j :=
      (crossoverStandardizedDriverHybridComponent_outside_readout (K i) (s i) p (g i j) a₂ 0 ha₂).1
    unfold F₁ F₂ F₃
    rw [← add_div, ← add_div]
    congr 1
    unfold R
    simp only [hOutside]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      unfold A B C D E
      ring
  simp_rw [hEq]
  exact tendsto_measure_crossoverThreeComplexErrors Λ F₁ F₂ F₃ h₁ h₂ h₃ hε

end NHBandPoisson
