module

public import NHBandPoisson.CrossoverCompactBridgeMarginalLp
public import NHBandPoisson.CrossoverCompactStandardLogMoments

/-! Standardized logarithms have uniform marginal moments in the
actual compact bridge ensemble at positive total time. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

theorem exists_eventually_memLp_crossoverCompactBridge_standardizedLog_le
    (k : ℕ) {T : ℝ} (hT : 0<T) (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n)
    (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G[k]→M[k]) (hζ : Measurable ζ) (p : ℕ) {C : ℝ} (hC : 0≤C)
    (hMom : ∀ t : ℝ, 0<t → t≤1 →
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      MemLp ζ (p:ℝ≥0∞) η ∧ eLpNorm ζ (p:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t)) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ i : Fin (l n+1),
      let ν := ginibreSpectralHeatBridge k (t n) (l n)
      let z (x : Fin (l n+1)→G[k]) := crossoverCompactStandardizedLog ζ (t n) (x i)
      MemLp z (p:ℝ≥0∞) ν ∧ eLpNorm z (p:ℝ≥0∞) ν≤ENNReal.ofReal B := by
  obtain ⟨D,hD,hBridge⟩ :=
    exists_eventually_memLp_crossoverCompactBridge_eval_le (E:=V[k]) k hT l t ht ht₀ hTime hl (p:ℝ≥0∞)
  refine ⟨D.toReal*(2*C),by positivity,?_⟩
  filter_upwards [hBridge,ht₀.eventually_le_const zero_lt_one] with n hn ht₁ i
  let η := H[k].withDensity (ginibreSpectralHeatKernel k (t n))
  let f := crossoverCompactStandardizedLog ζ (t n)
  have hf : Measurable f := measurable_crossoverCompactStandardizedLog ζ hζ _
  obtain ⟨hLp,hNorm⟩ := hMom _ (ht n) ht₁
  obtain ⟨hILp,hINorm⟩ := memLp_and_eLpNorm_id_crossoverCompactStandardizedLog_map_le
    η ζ hζ (ht n) hLp hNorm
  have hMeas : AEStronglyMeasurable (id : V[k]→V[k]) (η.map f) :=
    continuous_id.aestronglyMeasurable
  have hFLp : MemLp f (p:ℝ≥0∞) η := (memLp_map_measure_iff hMeas hf.aemeasurable).mp hILp
  rw [eLpNorm_map_measure hMeas hf.aemeasurable] at hINorm
  have h := hn f hFLp i
  refine ⟨h.1,h.2.trans ((mul_le_mul' le_rfl hINorm).trans_eq ?_)⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD]

end NHBandPoisson
