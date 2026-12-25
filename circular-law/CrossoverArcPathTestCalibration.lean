module

public import CrossoverArcAbsoluteCalibration
public import NHBandPoisson.CrossoverArcCompanionPathTestCoarea
public import NHBandPoisson.CrossoverArcPrincipalPathTestLimit

/-! Absolute normalization of the path-tested companion density for
the actual finite matrix ensemble and bounded spatial profiles. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

open scoped ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcIntervalCenterDensityPathTest {l : ℕ} (k : ℕ) (w : ℂ) (d : unitInterval)
    (a : Fin (l+1)→ℂ) (ψ : P→ℝ) : ℝ≥0∞ :=
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let A := crossoverArcDiscreteInterval l d
  crossoverRingArcSpatialCompanionDensityPathTest h (Nat.add_comm 1 m) A a
    (crossoverArcIntervalMicroscopicScale l k : ℂ) 0 w (fun _ ↦ (∑ i∈A,a i)/(l+1:ℂ))
    (fun x ↦ ENNReal.ofReal (ψ (crossoverRankOneFreeLogPath x)))

theorem eventually_crossoverArcIntervalCenterDensityPathTest_eq_chart
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Measurable ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    ∀ᶠ n in atTop, crossoverArcIntervalCenterDensityPathTest (k n) w d (a n) ψ=
      ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcPrincipalIntervalPathTestMoment (k n) w d (a n) (fun p ↦ (ψ p:ℂ))).re) := by
  let σ n := crossoverArcIntervalMicroscopicScale (l n) (k n)
  let β n (i : Fin (l n+1)) := (σ n:ℂ)*a n i
  let g n (i : Fin (l n+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
  let γ n := crossoverArcIntervalGauge d (a n) w
  obtain ⟨δ,hδ,H⟩ := exists_tendsto_crossoverArcCompanionDefectSum
  let ε := min δ (Real.pi/2)
  have hε : ε∈Ioc 0 δ := ⟨lt_min hδ (half_pos Real.pi_pos),min_le_left _ _⟩
  have hπ : 2*ε≤Real.pi := by linarith only [min_le_right δ (Real.pi/2)]
  have hBudget := eventually_crossoverArcPrincipalInterval_source_bounds l k hLen hRatio w d a hB ha
  obtain ⟨hTop,_⟩ := H ε hε l k β g (fun n ↦ (σ n:ℂ)*w) γ (fun n ↦ σ n*B)
    hk (show 0<τ+1 by positivity) (sq_nonneg (B+‖w‖)) (Real.exp_nonneg (2*(‖w‖*B))) hBudget
  filter_upwards [hTop] with n hn
  let A := crossoverArcDiscreteInterval (l n) d
  have hA : A.Nonempty := ⟨_,Finset.mem_Iic.mpr le_rfl⟩
  let m := l n+(l n+1)*k n
  have hh : (l n+1)*(1+k n)=m+1 := by unfold m; ring
  let b (_ : ℂ) := (∑ i∈A,a n i)/(l n+1:ℂ)
  have hσ : (k n+1:ℝ)*(l n+1:ℝ)*‖(σ n:ℂ)‖^2=1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact crossoverArcIntervalMicroscopicScale_normalization _ _
  have hSite : (fun i ↦ crossoverRingArcSpatialSite (k:=k n) A (a n) (σ n:ℂ) 0 (i,0))=β n := by
    funext i
    simp [crossoverRingArcSpatialSite,β]
  have hG (i) : g n i=(if i∈A then (1:ℂ) else 0) := crossoverArcIntervalMark_mesh_eq d i
  have hGauge : -w*conj (b 0)=γ n := neg_mul _ _
  have hDensity := crossoverRingArcSpatialCompanionDensityPathTest_eq_signedChart (hLen n)
    hh (Nat.add_comm 1 m) A hA (a n) (σ n:ℂ) 0 w b hσ (ε:=ε) (ρ:=2*ε)
    le_rfl hπ ψ hψ hψ₀ hψ₁
  dsimp only at hDensity
  rw [hSite,← funext hG,hGauge] at hDensity
  exact hDensity hn

/-- The path-tested density of the actual arc pencil has the calibrated
spatial limit for every bounded sequence of microscopic profiles. -/
theorem tendsto_crossoverArcIntervalCenterDensityPathTest
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (w : ℂ) (d : unitInterval) (a : ∀ n,Fin (l n+1)→ℂ)
    {B : ℝ} (hB : 0≤B) (ha : ∀ n i,‖a n i‖≤B)
    (ψ : P→ℝ) (hψ : Continuous ψ) (hψ₀ : ∀ p,0≤ψ p) (hψ₁ : ∀ p,ψ p≤1) :
    let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    Tendsto (fun n ↦ crossoverArcIntervalCenterDensityPathTest (k n) w d (a n) ψ) atTop
      (𝓝 (ENNReal.ofReal (Real.pi⁻¹*
        (crossoverArcContinuumPathTestMoment T d w (fun p ↦ (ψ p:ℂ))).re))) := by
  intro T
  let Ψ (p : P) := (ψ p:ℂ)
  have hM (p : P) : ‖Ψ p‖≤1 := by
    change ‖(ψ p:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (hψ₀ p)]
    exact hψ₁ p
  obtain ⟨c,_,hMass,H⟩ := exists_tendsto_crossoverArcPrincipalIntervalPathTestMoment_withIntensity
    hτ l k hl hk hLen hRatio Ψ (Complex.continuous_ofReal.comp hψ) hM
  have hCenter := tendsto_crossoverRankOneSpectralDensity hτ l k hl hk hLen (by simpa using hRatio)
    (fun _ ↦ 0) 0 (by simp) tendsto_const_nhds
  have hOne : Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 1) := by
    simpa only [crossoverArcCenterIntensityRatio,mul_inv_cancel₀ Real.pi_ne_zero] using hCenter.const_mul Real.pi
  have hc : c=1 := tendsto_nhds_unique hMass hOne
  have hLimit := H w d a hB ha
  rw [hc,Complex.ofReal_one,one_mul] at hLimit
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp hLimit
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hRe.const_mul Real.pi⁻¹)
  refine hh.congr' ?_
  filter_upwards [eventually_crossoverArcIntervalCenterDensityPathTest_eq_chart hτ l k hk hLen hRatio w d a hB ha
    ψ hψ.measurable hψ₀ hψ₁] with n hn
  exact hn.symm

end NHBandPoisson
