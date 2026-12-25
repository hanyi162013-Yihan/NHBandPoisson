module

public import NHBandPoisson.CrossoverCompactFreeHeatCubicWindow
public import NHBandPoisson.CrossoverCompactCubicBoundedLog
public import NHBandPoisson.CompactPhaseCharacteristicLimit

/-! Characteristic expectations of a phase computed on a retained
prefix. Fixed cutoff changes affect only the negligible exit event. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ

theorem measurable_crossoverCompactLinearCubicPhase_prefix
    {k L m : ℕ} {ζ : G[k]→M[k]} (hζ : Measurable ζ) (e : Fin m→Fin L) (q W : ℝ) :
    Measurable (fun x : Fin L→G[k] ↦ crossoverCompactLinearCubicPhase q W (ζ ∘ x ∘ e)) :=
  (measurable_crossoverCompactLinearCubicPhase _ _).comp
    (measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply (e i)))

theorem integral_compactPhaseCharacter_prefix_pi
    {k L m : ℕ} (hm : m≤L) (η : Measure G[k]) [IsProbabilityMeasure η]
    {ζ : G[k]→M[k]} (hζ : Measurable ζ) (q W ξ : ℝ) :
    (∫ x : Fin L→G[k],compactPhaseCharacter ξ (crossoverCompactLinearCubicPhase q W
      (ζ ∘ x ∘ Fin.castLE hm)) ∂Measure.pi (fun _ : Fin L ↦ η)) =
      ∫ x : Fin m→G[k],compactPhaseCharacter ξ (crossoverCompactLinearCubicPhase q W (ζ ∘ x))
        ∂Measure.pi (fun _ : Fin m ↦ η) := by
  let e : Fin m ↪ Fin L := ⟨Fin.castLE hm,Fin.castLE_injective hm⟩
  have hRead := measurePreserving_pi_restrict_embedding e η
  let f (x : Fin m→G[k]) := compactPhaseCharacter ξ (crossoverCompactLinearCubicPhase q W (ζ ∘ x))
  have hf : Measurable f :=
    (measurable_compactPhaseCharacter ξ).comp (measurable_crossoverCompactLinearCubicPhase_prefix hζ id q W)
  exact (integral_map hRead.measurable.aemeasurable (hRead.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans
    (congrArg (fun P ↦ ∫ x,f x ∂P) hRead.map_eq)

set_option maxHeartbeats 4500000 in
theorem tendsto_dist_integral_compactPhaseCharacter_prefix_zero_of_log_diff
    {k : ℕ} (L m : ℕ→ℕ) (hm : ∀ n,m n≤L n) (μ : ∀ n,Measure (Fin (L n)→G[k]))
    [∀ n,IsProbabilityMeasure (μ n)] (q W : ℕ→ℝ) (ξ : ℝ)
    {ζ ζ' : G[k]→M[k]} (hζ : Measurable ζ) (hζ' : Measurable ζ')
    (h : Tendsto (fun n ↦ μ n {x | (ζ ∘ x)≠(ζ' ∘ x)}) atTop (𝓝 0)) :
    let P n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ ∘ x ∘ Fin.castLE (hm n))
    let P' n (x : Fin (L n)→G[k]) := crossoverCompactLinearCubicPhase (q n) (W n) (ζ' ∘ x ∘ Fin.castLE (hm n))
    Tendsto (fun n ↦ dist (∫ x,compactPhaseCharacter ξ (P n x) ∂μ n)
      (∫ x,compactPhaseCharacter ξ (P' n x) ∂μ n)) atTop (𝓝 0) := by
  intro P P'
  have hP (n : ℕ) : Measurable (P n) :=
    measurable_crossoverCompactLinearCubicPhase_prefix hζ (Fin.castLE (hm n)) _ _
  have hP' (n : ℕ) : Measurable (P' n) :=
    measurable_crossoverCompactLinearCubicPhase_prefix hζ' (Fin.castLE (hm n)) _ _
  let Z (n : ℕ) (x : Fin (L n)→G[k]) := ζ ∘ x
  let Z' (n : ℕ) (x : Fin (L n)→G[k]) := ζ' ∘ x
  let Q (n : ℕ) (z : Fin (L n)→M[k]) :=
    crossoverCompactLinearCubicPhase (q n) (W n) (z ∘ Fin.castLE (hm n))
  have hr := tendsto_integral_norm_compactPhaseCharacter_zero_of_readout_diff μ ξ Z Z' Q hP hP' h
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hr
  rw [dist_eq_norm]
  exact norm_integral_compactPhaseCharacter_sub_le (μ n) ξ (hP n) (hP' n)

set_option maxHeartbeats 4500000 in
theorem dist_integral_compactPhaseCharacter_prefix_le
    {k L m : ℕ} (e : Fin m→Fin L) (μ : Measure (Fin L→G[k])) [IsProbabilityMeasure μ]
    {ζ : G[k]→M[k]} (hζ : Measurable ζ) {s : ℝ} (hs : 0≤s) (hSize : ∀ u,‖ζ u‖≤s)
    (q W ξ : ℝ) :
    let F (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W (ζ ∘ x)
    let P (x : Fin L→G[k]) := crossoverCompactLinearCubicPhase q W (ζ ∘ x ∘ e)
    dist (∫ x,compactPhaseCharacter ξ (F x) ∂μ) (∫ x,compactPhaseCharacter ξ (P x) ∂μ)≤
      (2*|ξ|)*∫ x,|F x-P x| ∂μ := by
  intro F P
  have hZ : Measurable (fun x : Fin L→G[k] ↦ ζ ∘ x) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply i)
  have hZ' : Measurable (fun x : Fin L→G[k] ↦ ζ ∘ x ∘ e) :=
    measurable_pi_iff.mpr fun i ↦ hζ.comp (measurable_pi_apply (e i))
  have hF : Measurable F := (measurable_crossoverCompactLinearCubicPhase _ _).comp hZ
  have hP : Measurable P := (measurable_crossoverCompactLinearCubicPhase _ _).comp hZ'
  have hIF : Integrable F μ :=
    integrable_crossoverCompactLinearCubicPhase_of_bounded q W _ hZ hs (fun x i ↦ hSize (x i))
  have hIP : Integrable P μ :=
    integrable_crossoverCompactLinearCubicPhase_of_bounded q W _ hZ' hs (fun x i ↦ hSize (x (e i)))
  rw [dist_eq_norm]
  exact (norm_integral_compactPhaseCharacter_sub_le μ ξ hF hP).trans
    (integral_norm_compactPhaseCharacter_sub_le μ ξ hF hP ((hIF.sub hIP).abs))

end NHBandPoisson
