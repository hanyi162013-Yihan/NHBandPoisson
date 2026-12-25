module

public import NHBandPoisson.PoissonRatioSharpStatement
public import NHBandPoisson.PoissonRatioMarginalShift
public import NHBandPoisson.PoissonRatioLower

/-! Two-sided version of the translation argument in Section 4.1. Use
the shift p on the tilted good set for the upper bound and the shift
−p on the original good set for the lower bound. Both are controlled
by the same pointwise estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The logarithmic moment has leading term τ(p²−p)/2 with an
arbitrarily small relative error on the τ scale, uniformly for |p| ≤ 1. -/
theorem poisson_ratio_sharp_mgf {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    PoissonRatioSharpMGF δ := by
  intro ε hε
  obtain ⟨D,hD,N,hN⟩ := poisson_marginal_log_shift hδ hδ' hε
  obtain ⟨M,hM⟩ := probeRatio_width hδ D
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,eventually_ge_atTop 45]
    with W hw hN₀ h45 n hn hn' z hz i j p hp
  obtain ⟨k,rfl⟩ : ∃ k,W = k+2 := ⟨W-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l,n = l+1 := ⟨n-1,by omega⟩
  rcases i with ⟨r,a⟩
  let q := ‖z‖^2
  let w := (k:ℝ)+2
  let τ := (openBlockDistance r j:ℝ) / probeRatioScale w q
  have hq : q ∈ Icc (0:ℝ) (1-δ) := ⟨sq_nonneg _,hz⟩
  have hw' := (hM (k+2) hw).2.1
  have hwide : 12 ≤ δ*w := by simpa only [w,Nat.cast_add,Nat.cast_ofNat] using hw'
  let G := probeScoreSet (k+2) r q
  have hG : MeasurableSet G := (isClosed_probeScoreSet _ _ _).measurableSet
  have hhalf := fun (s : ℝ) (hs : |s|≤1) ↦
    probeTiltTest_half_mass k h45 (show 0<l by omega) r j hδ hq hw' hs
  have hshift := hN k l hN₀ (by omega) hn' q hq r j
  let U := τ * ((p^2-p)/2 + ε) + D
  let V := τ * ((p^2-p)/2 - ε) - D
  have hU : Integrable (fun X ↦ Real.exp (-p*openColumnLogRatio (r,a) j z X))
      (openMatrixLaw (k+2) (l+1)) ∧
      (∫ X, Real.exp (-p*openColumnLogRatio (r,a) j z X) ∂openMatrixLaw (k+2) (l+1)) ≤
        2 * Real.exp U := by
    apply openColumnLogRatio_integral (by omega) (r,a) j z p (by positivity)
    rw [probeKernelIncrement_law k z r a hδ hq hwide (measurable_probeTiltTest r j p)]
    have he : U = -(τ * ((p-p^2)/2 - ε) - D) := by unfold U; ring
    rw [he]
    exact probeTranslate_marginal k z r hδ hq hwide
      (show Measurable (fun y ↦ -p * probeLogRatio r j y) from
        (continuous_probeLogRatio r j).measurable.const_mul _)
      (probeRatioShift r j w q p) G hG (hhalf p hp) (fun y hy ↦ hshift y hy p hp)
  have hV : Real.exp V / 2 ≤
      (∫ X, Real.exp (-p*openColumnLogRatio (r,a) j z X) ∂openMatrixLaw (k+2) (l+1)) := by
    refine openColumnLogRatio_integral_lower k r j a z hδ hq hwide hU.1
      (probeRatioShift r j w q (-p)) G hG (hhalf 0 (by norm_num)) ?_
    intro y hy
    have hs := hshift y hy (-p) (by simpa only [abs_neg] using hp)
    have he := probeLogRatio_shift r j y w q (-p) 1
    rw [one_smul,mul_one] at he
    rw [he]
    unfold V τ w q
    dsimp only [w,q] at hs
    linarith only [hs]
  have ht : poissonColumnTime (r,a) j z = τ := by
    simp only [poissonColumnTime,τ,w,q,Nat.cast_add,Nat.cast_ofNat]
  dsimp only
  rw [ht]
  exact ⟨hU.1,hV,hU.2⟩

end NHBandPoisson

