module

public import NHBandPoisson.GinibreRingRadialReplacement
public import NHBandPoisson.GinibreSchurGramFrameLift

/-! Radial replacement for the normalized Gram fields in the exact simplex integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

set_option maxHeartbeats 6000000 in
theorem exists_norm_ginibreGramRadialReplacement_le_exp (hk : 0 < k)
    {qMax : ℝ} (hqMax₀ : 0 ≤ qMax) (hqMax : qMax < 1) :
    ∃ b > 0, ∃ σ > 0, ∃ C > 0, ∃ K ≥ 1,
      ∀ (l n m : ℕ), 3 ≤ l+1 → 4*(k*k) ≤ k+n →
      ∀ (d : (F ⊕ Fin m) ≃ Site (k+n) (l+1)) (B : Fin (l+1) → M),
      (∀ i,(B i).PosDef) → (∑ i,B i)=1 →
      ∀ (z : F → ℂ) (A : M) (Y : Fin (l+1) → ComplexUnitary F) (q : ℝ),
      (∀ a, ‖z a‖ ≤ 1) → 0 ≤ q → q ≤ qMax →
      (∀ i, IsUnit (ginibreRingAngularLower Y i).det) →
      (∀ i, ‖ginibreRingRadialShift z Y i-q • (1:M)‖ ≤ b) →
      let w : ℝ := ((k+n:ℕ):ℝ)
      let Q := ginibreGramBlockAmplitude B
      let U := ginibreGramBlockComplement B
      let Prefactor := ginibreRingRadialReplacementPrefactor w n z Y
      let α := (1/3)*ginibreSchurMassCost B A
      ‖(∫ X : Fin (l+1) → M, ginibreRingRedistributedIntegrand z A Q U X Y n
          ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w k k)) -
        Prefactor *
          ∫ X : Fin (l+1) → M, ginibreRingSpecialRadialFactor z A Q U
            (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
            ∂Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw w (k+n) k)‖ ≤
        ‖Prefactor‖*(C*((l+1:ℕ):ℝ)*K^(l+1)*Real.exp (4*(k:ℝ)*α-σ*w)) := by
  obtain ⟨b,hb,σ,hσ,C,hC,K,hK,H⟩ := exists_norm_ginibreRingRadialReplacement_le_exp hk hqMax₀ hqMax
  refine ⟨b,hb,σ,hσ,C,hC,K,hK,?_⟩
  intro l n m hL hn d B hB hSum z A Y q hz hq hq' hInv hShift w Q U Prefactor α
  obtain ⟨u,hu,hS⟩ := exists_ginibreGramBlockAmplitude_squareRoots d B hB hSum
  let S (i : Fin (l+1)) := ginibreRingBlockRows Q i
  have hU : Uᴴ*U=1 := ginibreFrameComplement_isometry _ Q
  have hCost : schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A=ginibreSchurMassCost B A := by
    rw [← ginibreSchurMassCost_eq_ringSchurCost hL,hu]
  have h := H l n m hL hn d u Q U S hU hS z A Y q hz hq hq' hInv hShift
  dsimp only at h
  rw [hCost] at h
  exact h

end NHBandPoisson
