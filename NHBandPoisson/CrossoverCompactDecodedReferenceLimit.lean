module

public import NHBandPoisson.CrossoverCompactGaugeConvergence
public import NHBandPoisson.CrossoverCompactBridgeLoopSupport

/-! Reconstructing the original angular increments in the local
fractional chart preserves the compact heat reference path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)

set_option maxHeartbeats 5500000 in
theorem exists_tendsto_crossoverCompactDecodedReferenceLaw (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) {T : ℝ} (hT : 0<T) :
    ∃ (P : ProbabilityMeasure C(unitInterval,E[k])) (R s : ℝ),
      crossoverCompactBridgeHasSchedules k hT P ∧ 0<R ∧ 0<s ∧
      ∀ {b D : ℝ},0≤b → b<1 → 0<D →
      ∀ (l : ℕ→ℕ) (τ q : ℕ→ℝ) (hτ : ∀ n,0<τ n),
      Tendsto τ atTop (𝓝 0) → Tendsto (fun n ↦ (l n+1:ℝ)*τ n) atTop (𝓝 T) →
      (∀ᶠ n in atTop,q n∈Icc 0 qMax) →
      ∀ {δ : ℝ},0<δ → ∀ (ζ : ℕ→G[k]→M[k]),
      (∀ n v,(ζ n v).IsHermitian ∧ ‖ζ n v‖≤s) →
      (∀ n v,ginibreAngularStepEnergy v<δ → ginibreMatrixExponential (Complex.I • ζ n v)=v.val) →
      (∀ n v,δ≤ginibreAngularStepEnergy v → ζ n v=0) →
      let Ω (n : ℕ) := Fin (l n+1)→G[k]
      let p (n : ℕ) := (finRotate (l n+1)).symm
      let β (n : ℕ) := ginibreAngularIncrementWeight (q n)
      ∀ ξ : ∀ n,Ω n→Fin (l n+1)→M[k], (∀ n,Measurable (ξ n)) →
      ∀ hξ : ∀ n x i,(ξ n x i).IsHermitian,
      (∀ n x i,‖ξ n x i‖≤R) →
      (∀ n x,ginibreCyclicIncrementTransfer (p n) (β n) (1-β n) (ξ n x)=ζ n∘x) →
      (∀ n x i,‖ξ n x i‖≤D*ginibreGeometricMemory (p n) b (fun j ↦ ‖ζ n (x j)‖) i) →
      let γ (n : ℕ) (x : Ω n) (i : Fin (l n+1)) := ginibreHermitianExponential (ξ n x i) (hξ n x i)
      let μ (n : ℕ) : ProbabilityMeasure (Ω n) :=
        ⟨ginibreSpectralHeatBridge k (τ n) (l n),isProbabilityMeasure_ginibreSpectralHeatBridge k (hτ n) _⟩
      Tendsto (fun n ↦ (μ n).map (crossoverCompactBridgeInterpolatedPath (l n) ∘ γ n)) atTop (𝓝 P) := by
  obtain ⟨P,hP,_,hWeak⟩ := exists_crossoverCompactBridgeLoopLimit k hk hT
  obtain ⟨R,s,hR,hs,H⟩ := exists_dist_crossoverCompactFractionalGauge_path_le k hk hq₀ hq₁
  refine ⟨P,R,s,hP,hR,hs,?_⟩
  intro b D hb hb' hD l τ q hτ hStep hTime hq δ hδ ζ hζ hExp hZero Ω p β ξ hξM hξ hξR hTrans hMem γ μ
  obtain ⟨K,hK,H⟩ := H hb hb' hD
  have hCrit : ∀ᶠ n in atTop,0<τ n ∧ 1≤l n ∧ T/2≤(l n+1:ℝ)*τ n ∧ (l n+1:ℝ)*τ n≤2*T := by
    filter_upwards [hStep.eventually (gt_mem_nhds (half_pos hT)),
      hTime.eventually (lt_mem_nhds (half_lt_self hT)),
      hTime.eventually (gt_mem_nhds (show T<2*T by linarith only [hT]))] with n h0 h1 h2
    have hl : 1≤l n := by
      by_contra hn
      have he : l n=0 := Nat.eq_zero_of_le_zero (by omega)
      rw [he,Nat.cast_zero,zero_add,one_mul] at h1
      exact (not_lt_of_ge h0.le) h1
    exact ⟨hτ n,hl,h1.le,h2.le⟩
  have hLoc : ∀ᶠ n in atTop,∀ x : Ω n,(∀ i,ginibreAngularStepEnergy (x i)<δ) →
      ∀ e : ℝ,0≤e → (∀ i,ginibreAngularStepEnergy (x i)≤e^2) →
      dist (crossoverCompactBridgeInterpolatedPath (l n) (γ n x))
        (crossoverCompactBridgeInterpolatedPath (l n) x)≤K*e := by
    filter_upwards [hq] with n hn
    intro x hx e he hE
    exact H (l n) hn (ζ n) (hζ n) (hExp n) (hZero n) x (ξ n x) (hξ n x)
      (hξR n x) (hTrans n x) (hMem n x) hx he hE
  have hγ (n : ℕ) : Measurable (γ n) := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.subtype_mk
    let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
    have hExpM : Continuous (fun X : M[k] ↦ ginibreMatrixExponential (Complex.I • X)) :=
      (show Continuous (ginibreMatrixExponential (k:=k)) from NormedSpace.exp_continuous).comp
        (continuous_const_smul Complex.I)
    exact hExpM.measurable.comp (measurable_pi_iff.mp (hξM n) i)
  refine tendsto_probabilityMeasure_map_of_coupled_dist_zero μ _ _ (fun n ↦
    (measurable_crossoverCompactBridgeInterpolatedPath (l n)).comp (hγ n))
    (fun n ↦ measurable_crossoverCompactBridgeInterpolatedPath (l n)) ?_ ?_
  · intro ε hε
    exact tendsto_crossoverCompactBridge_pathError_zero k (half_pos hT)
      (by linarith only [hT]) hδ hK l τ hStep hCrit γ hLoc hε
  · exact hWeak l τ hτ hStep hTime

end NHBandPoisson
