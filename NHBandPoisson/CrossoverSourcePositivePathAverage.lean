module

public import NHBandPoisson.CrossoverSourcePositiveEnergyTightness
public import NHBandPoisson.CrossoverSourcePathFreezing
public import NHBandPoisson.CrossoverPositiveClippedPressure
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The actual positive bridge prefix may conjugate each centered
lag product before summation on the entire ring. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "C[" k "]" => C(unitInterval, M[k])
local notation "X[" k "]" => HermitianMatrixCoordinates k
local notation "S[" k "]" => (C(unitInterval,Fin k→ℝ) × C(unitInterval,Fin k→Fin k→ℂ))
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))

def crossoverSourcePositivePrefixPath (k : ℕ) (p : S[k]) : C[k] :=
  ⟨fun t ↦ crossoverPositiveShearPathWeight k (p,t),
    (continuous_crossoverPositiveShearPathWeight k).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_crossoverSourcePositivePrefixPath (k : ℕ) :
    Continuous (crossoverSourcePositivePrefixPath k) :=
  ContinuousMap.continuous_of_continuous_uncurry (crossoverSourcePositivePrefixPath k)
    (continuous_crossoverPositiveShearPathWeight k)

theorem isUnit_crossoverSourcePositivePrefixPath (k : ℕ) (p : S[k]) (t : unitInterval) :
    IsUnit (crossoverSourcePositivePrefixPath k p t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_crossoverPositiveShearPathWeight k (p,t))

set_option maxHeartbeats 7700000 in
theorem tendsto_measureReal_crossoverSourcePositive_markedPrefixAverage_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (m : ∀ n, Fin (l n+1) → Fin (l n+1)) (r s : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let H (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) := (ginibreFrameActualTangentPrefix u (m n i)).val
    let y (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveStandardized (W n) (ginibreFrameQuadraticReadout u)
    let Z (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) :=
      (l n+1 : ℝ)⁻¹ • crossoverSourcePositiveLocalProduct (q n) r s (y n u) i
    Tendsto (fun n ↦ (μ n).real {u | ε < ‖∑ i, H n u i * Z n u i * (H n u i)⁻¹‖}) atTop (𝓝 0) := by
  intro μ H y Z
  let A (n : ℕ) := (crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize
  let J := crossoverSourcePositivePrefixPath (k+1)
  let T (n : ℕ) := crossoverClosedTangentStatePath (k+1) (l n)
  let g (n : ℕ) (i : Fin (l n+1)) := crossoverGridEndpoint (l n) (m n i).castSucc
  have hH (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) : H n u i = J (T n u) (g n i) :=
    (crossoverPositiveShearPathWeight_closedTangentState_at_grid _ _ _ _).symm
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) :=
    inferInstanceAs (IsProbabilityMeasure (A n : Measure U[k+1,l n]))
  let : ∀ n, IsProbabilityMeasure (μ n) := hμ
  have hq₀δ : q₀ ≤ 1-δ := le_of_tendsto hQL (.of_forall hBulk)
  have hq₀' : q₀ < 1 := by linarith
  have hT (n : ℕ) : Measurable (T n) := measurable_crossoverClosedTangentStatePath _ _
  obtain ⟨_,_,_,Q,hQ,_⟩ := exists_tendsto_crossoverPositiveClippedLikelihoodTests_and_reference
    k q hq₀ hq₀δ hδ hδ' hq hBulk hQL l hL W hW hWide hτ hRatio hFin
  let ν (n : ℕ) := (A n).map (T n)
  have hPath : ∀ p > (0 : ℝ), ∃ K : Set C[k+1], IsCompact K ∧
      (∀ f ∈ K, ∀ t, IsUnit (f t)) ∧
      ∀ᶠ n in atTop, (μ n).real {x | J (T n x) ∉ K} ≤ p := by
    intro p hp
    have hCompact : IsCompact (insert Q (range ν)) := hQ.isCompact_insert_range
    have hTight := isTightMeasureSet_of_isCompact_closure hCompact.closure
    obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      hTight (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp)
    refine ⟨J '' K,hK.image (continuous_crossoverSourcePositivePrefixPath _),?_ , ?_⟩
    · rintro _ ⟨v,hv,rfl⟩ t
      exact isUnit_crossoverSourcePositivePrefixPath _ _ _
    · apply Eventually.of_forall
      intro n
      have hSub : {x | J (T n x) ∉ J '' K} ⊆ (T n) ⁻¹' Kᶜ := by
        intro u hu hK'
        exact hu ⟨T n u,hK',rfl⟩
      have hUpper := (measure_mono (μ := μ n) hSub).trans (show (μ n) (T n ⁻¹' Kᶜ) ≤ ENNReal.ofReal p by
        rw [← Measure.map_apply (hT n) hK.isClosed.measurableSet.compl]
        exact hTail (ν n : Measure S[k+1]) ⟨ν n,mem_insert_of_mem _ (mem_range_self n),rfl⟩)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper).trans_eq (ENNReal.toReal_ofReal hp.le)
  let R (n : ℕ) := ginibreFrameQuadraticReadout (k := k) (n := l n)
  let Z₀ (n : ℕ) (x : Fin (l n) → X[k+1]) (i : Fin (l n+1)) :=
    (l n+1 : ℝ)⁻¹ • crossoverSourcePositiveLocalProduct (q n) r s
      (crossoverSourcePositiveStandardized (W n) x) i
  have hR (n : ℕ) : Measurable (R n) := measurable_ginibreFrameQuadraticReadout
  have hZ₀ (n : ℕ) (i : Fin (l n+1)) : Measurable (fun x ↦ Z₀ n x i) :=
    (continuous_const_smul ((l n+1 : ℝ)⁻¹)).measurable.comp
      ((continuous_crossoverSourcePositiveLocalProduct (q n) r s i).measurable.comp
        (measurable_crossoverSourcePositiveStandardized _ _ _))
  have hNorm (n : ℕ) (A : M[k+1]) : ‖(l n+1 : ℝ)⁻¹ • A‖ = ‖A‖ / (l n+1 : ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),div_eq_mul_inv,mul_comm]
  have hTight : ∀ p > (0 : ℝ), ∃ C ≥ 0, ∀ᶠ n in atTop, (μ n).real {u | C < ∑ i, ‖Z n u i‖} ≤ p := by
    intro p hp
    obtain ⟨C,hC,hLim⟩ := exists_crossoverSourcePositive_tightEnergy q hq₀ hq₀' hδ hδ' hq hBulk
      hQL l hL W hW hτ hRatio k hFin r s
    refine ⟨C,hC,?_⟩
    filter_upwards [hLim.eventually_le_const hp] with n hn
    have hE : MeasurableSet {x | C < ∑ i, ‖Z₀ n x i‖} := measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ (hZ₀ n i).norm)
    change (μ n).real (R n ⁻¹' {x | C < ∑ i, ‖Z₀ n x i‖}) ≤ p
    rw [measureReal_def,← Measure.map_apply (hR n) hE]
    exact hn
  have hAvg (S : ∀ n, Finset (Fin (l n+1))) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n ↦ (μ n).real {u | b < ‖∑ i ∈ S n, Z n u i‖}) atTop (𝓝 0) := by
    have h := tendsto_measureReal_crossoverSourcePositiveLocalAverage_gt q hq₀ hq₀' hδ hδ' hq hBulk
      hQL l hL W hW hτ hRatio k hFin S r s hb
    refine h.congr fun n ↦ ?_
    let E : Set (Fin (l n) → X[k+1]) := {x | b < ‖∑ i ∈ S n, Z₀ n x i‖}
    have hE : MeasurableSet E := measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ hZ₀ n i).norm
    have hEq : E = {x | b < ‖∑ i ∈ S n, crossoverSourcePositiveLocalProduct (q n) r s
        (crossoverSourcePositiveStandardized (W n) x) i‖/(l n+1 : ℝ)} := by
      ext x
      simp only [E,Z₀, ← Finset.smul_sum,hNorm]
    rw [← hEq]
    change ((μ n).map (R n)).real E = (μ n).real (R n ⁻¹' E)
    rw [measureReal_def,measureReal_def,Measure.map_apply (hR n) hE]
  have h := tendsto_measureReal_crossoverSource_conjugated_sum_norm_gt μ (fun n ↦ l n+1)
    (fun n u i ↦ J (T n u) (g n i)) Z hTight
    (exists_crossoverSource_mesh_of_tight_invertible_paths μ (fun n ↦ l n+1) (fun n u ↦ J (T n u)) g hPath)
    hAvg ε hε
  simpa only [hH] using h

theorem tendsto_measureReal_crossoverSourcePositive_prefixAverage_gt
    (q : ℕ → ℝ) {q₀ δ τ : ℝ} (hq₀ : 0 ≤ q₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : ∀ n, 0 ≤ q n) (hBulk : ∀ n, q n ≤ 1 - δ)
    (hQL : Tendsto q atTop (𝓝 q₀)) (l : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) (hWide : Tendsto W atTop atTop) (hτ : 0 < τ)
    (hRatio : Tendsto (fun n ↦ (l n + 1 : ℝ) / W n) atTop (𝓝 τ))
    (k : ℕ) (hFin : ∀ n, ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ < ⊤)
    (r s : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    let μ (n : ℕ) := ((crossoverQuadraticFrameArrayMeasure k (l n) (q n) (W n) (hFin n)).normalize :
      Measure U[k+1,l n])
    let H (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) := (ginibreFrameActualTangentPrefix u i).val
    let y (n : ℕ) (u : U[k+1,l n]) := crossoverSourcePositiveStandardized (W n) (ginibreFrameQuadraticReadout u)
    let Z (n : ℕ) (u : U[k+1,l n]) (i : Fin (l n+1)) :=
      (l n+1 : ℝ)⁻¹ • crossoverSourcePositiveLocalProduct (q n) r s (y n u) i
    Tendsto (fun n ↦ (μ n).real {u | ε < ‖∑ i, H n u i * Z n u i * (H n u i)⁻¹‖}) atTop (𝓝 0) :=
  tendsto_measureReal_crossoverSourcePositive_markedPrefixAverage_gt q hq₀ hδ hδ' hq hBulk hQL l hL
    W hW hWide hτ hRatio k hFin (fun _ ↦ id) r s hε

end NHBandPoisson
