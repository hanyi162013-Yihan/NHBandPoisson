module

public import NHBandPoisson.CrossoverCompactBridgeFiniteSchedules
public import NHBandPoisson.MeasureTotalVariationMapProduct

/-! Lattice observation laws for finite compact bridge schedules
converge in total variation, including after measurable readouts. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

set_option maxHeartbeats 6100000 in
theorem tendsto_tvDist_crossoverCompactBridge_latticeSchedules
    (k m : ℕ) (d : ℕ→Fin (m+1)→ℕ) (r : ℕ→ℕ) (τ : ℕ→ℝ)
    (hd : ∀ j i,0<d j i) (hτ : ∀ j,0<τ j)
    (s₀ : Fin (m+1)→ℝ) {r₀ : ℝ} (hs₀ : ∀ i,0<s₀ i) (hr₀ : 0<r₀)
    (hStep : Tendsto (fun j i ↦ (d j i:ℝ)*τ j) atTop (𝓝 s₀))
    (hRest : Tendsto (fun j ↦ (r j+1:ℝ)*τ j) atTop (𝓝 r₀))
    {Y : Type*} [MeasurableSpace Y] (f : (Fin (m+1)→G[k])→Y) (hf : Measurable f) :
    let L (j : ℕ) := ∑ i,d j i
    let V (j : ℕ) (x : Fin (L j+r j+1)→G[k]) :=
      crossoverCompactHeatBlockProducts (d j) (fun i ↦ x (Fin.castSucc (Fin.castAdd (r j) i)))
    let Q := (Measure.pi (fun _ : Fin (m+1) ↦ H[k])).withDensity
      (crossoverCompactBridgeScheduleDensity k s₀ r₀)
    Tendsto (fun j ↦ tvDist (((ginibreSpectralHeatBridge k (τ j) (L j+r j)).map (V j)).map f)
      (Q.map f)) atTop (𝓝 0) := by
  intro L V Q
  let μ := Measure.pi (fun _ : Fin (m+1) ↦ H[k])
  let s (j : ℕ) (i : Fin (m+1)) := (d j i:ℝ)*τ j
  let t (j : ℕ) := (r j+1:ℝ)*τ j
  let Q' (j : ℕ) := μ.withDensity (crossoverCompactBridgeScheduleDensity k (s j) (t j))
  have hs (j : ℕ) (i : Fin (m+1)) : 0<s j i := mul_pos (Nat.cast_pos.mpr (hd j i)) (hτ j)
  have ht (j : ℕ) : 0<t j := mul_pos (by positivity) (hτ j)
  have hQ : Tendsto (fun j ↦ tvDist (Q' j) Q) atTop (𝓝 0) :=
    tendsto_tvDist_crossoverCompactBridgeSchedule k m s t s₀ hs ht hs₀ hr₀ hStep hRest
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
    (Eventually.of_forall fun _ ↦ tvDist_nonneg) (Eventually.of_forall fun j ↦ ?_)
  have hV : (ginibreSpectralHeatBridge k (τ j) (L j+r j)).map (V j)=Q' j :=
    map_crossover_compactBridge_blockProducts k (m+1) (r j) (d j) (hd j) (hτ j)
  rw [hV]
  let _ : IsProbabilityMeasure Q := ⟨by
    unfold Q
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lintegral_crossoverCompactBridgeScheduleDensity k m s₀ hs₀ hr₀⟩
  let _ : IsProbabilityMeasure (Q' j) := ⟨by
    unfold Q'
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lintegral_crossoverCompactBridgeScheduleDensity k m (s j) (hs j) (ht j)⟩
  exact tvDist_map_le_of_measurable (Q' j) Q hf

end NHBandPoisson
