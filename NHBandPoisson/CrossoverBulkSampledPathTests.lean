module

public import NHBandPoisson.CrossoverPhysicalSampledDeterminant
public import NHBandPoisson.CrossoverSourceJointMovingTests

/-! Bounded tests of the sampled physical determinant converge
uniformly on compact sets of positive paths and angular loops. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "Q" => F×F
local notation "G" => ComplexUnitary F
local notation "X" => C(unitInterval,F→ℝ)×C(unitInterval,F→F→ℂ)
local notation "Y" => C(unitInterval,EuclideanSpace ℂ Q)

set_option maxHeartbeats 6300000 in
theorem crossoverBulkSampledPathTests_approximate
    (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (u₀ : G) (S : Matrix Q Q ℂ) (c : ℕ→ℂ) (c₀ : ℂ) (hc : Tendsto c atTop (𝓝 c₀))
    (g : (X×Y)→ᵇℂ) (f : ℂ→ᵇℂ) :
    let E n (x : X×Y) := crossoverPhysicalTensorPaths u₀ S (c n)
      (crossoverPhysicalStateGram (l n) x.1) x.2
    let E₀ (x : X×Y) := crossoverPhysicalTensorPaths u₀ S c₀ (crossoverPhysicalLimitGram x.1) x.2
    let v n (x : X×Y) := g x*f (crossoverBlockEulerSampledDeterminant (l n) (E n x).1 (E n x).2)
    ∃ F₀ : (X×Y)→ᵇℂ,
      (∀ x,F₀ x=g x*f (crossoverBlockEulerResponseDeterminant (E₀ x).1 (E₀ x).2)) ∧
      (∀ n,Continuous (v n)) ∧
      (∀ n x,‖v n x‖≤‖g‖*‖f‖) ∧
      ∀ K : Set (X×Y),IsCompact K → ∀ ε>0,
        ∀ᶠ n in atTop,∀ z∈K,‖v n z-F₀ z‖≤ε := by
  intro E E₀ v
  let I := Q⊕Q
  let _ : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  let P := C(unitInterval,Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ)
  have hPath := continuous_crossoverPhysicalTensorPaths u₀ S
  have hE : ∀ n,Continuous (E n : X×Y→P×P) := fun n ↦
    hPath.comp (continuous_const.prodMk (((continuous_crossoverPhysicalStateGram (l n)).comp
      continuous_fst).prodMk continuous_snd))
  have h₀ : Continuous (E₀ : X×Y→P×P) := hPath.comp
    (continuous_const.prodMk ((continuous_crossoverPhysicalLimitGram.comp continuous_fst).prodMk continuous_snd))
  let F₀ := g * f.compContinuous ⟨_,continuous_crossoverBlockEulerResponseDeterminant.comp h₀⟩
  refine ⟨F₀,fun _ ↦ rfl,fun n ↦ ?_,fun n x ↦ ?_,fun K hK ε hε ↦ ?_⟩
  · exact g.continuous.mul (f.continuous.comp ((continuous_crossoverBlockEulerSampledDeterminant (l n)).comp (hE n)))
  · unfold v
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · refine (eventually_crossoverArc_uniformOn_compact_of_moving_paths F₀.continuous ?_ hK hε).mono
      (fun _ h z hz ↦ (h z hz).le)
    intro m x x₀ hm hx
    have hGram := tendsto_crossoverPhysicalStateGram_varying (l ∘ m) (hl.comp hm)
      (fun n ↦ (x n).1) x₀.1 (continuous_fst.continuousAt.tendsto.comp hx)
    have hV : Tendsto (fun n ↦ E (m n) (x n)) atTop (𝓝 (E₀ x₀)) := hPath.continuousAt.tendsto.comp
      ((hc.comp hm).prodMk_nhds (hGram.prodMk_nhds (continuous_snd.continuousAt.tendsto.comp hx)))
    have hBorder := tendsto_crossoverBlockEulerSampledDeterminant_response
      (l ∘ m) (hl.comp hm) (fun n ↦ E (m n) (x n)) (E₀ x₀) hV
    exact (g.continuous.continuousAt.tendsto.comp hx).mul
      (f.continuous.continuousAt.tendsto.comp hBorder)

end NHBandPoisson
