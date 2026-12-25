module

public import NHBandPoisson.CrossoverRankOneSpectralDensity

/-! The unmarked Schur intensity fixes the amplitude of the angular
likelihood law. Both limits use the same radial integral at unit test. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

/-- The central one-point intensity divided by the circular-law value. -/
def crossoverArcCenterIntensityRatio (l k : ℕ) : ℝ :=
  Real.pi * (crossoverRankOneSpectralDensity l k 0 / (crossoverRankOneRingSize l k : ℝ))

theorem eventually_crossoverArcCenterIntensityRatio_eq_unitTest
    (l k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hLen : ∀ n, 3 ≤ l n + 1) :
    ∀ᶠ n in atTop, (crossoverArcCenterIntensityRatio (l n) (k n) : ℂ) =
      crossoverRankOnePinnedWindingIntegral (l n) (k n) 0 (fun _ ↦ 1) := by
  have hBulk : (1:ℝ) ≤ 1-‖(0:ℂ)‖^2 := by norm_num
  obtain ⟨ε,hε,K,H⟩ := exists_crossoverPinnedPhysicalRankOneDefectDensity_ne_top zero_lt_one le_rfl
  filter_upwards [hk.eventually_ge_atTop K,hk.eventually_ge_atTop (schurFlagRegularityMinWidth 1)] with n hn hW
  have h := coe_crossoverRankOneSpectralDensity_eq_pinned zero_lt_one le_rfl (l n) (k n)
    (hLen n) (by omega) 0 hBulk (fun j D ↦ H _ hn (hLen n) 0 hBulk ε ⟨hε,le_rfl⟩ D j)
  have hN : (crossoverRankOneRingSize (l n) (k n):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (crossoverRankOneRingSize_pos _ _).ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold crossoverArcCenterIntensityRatio
  push_cast
  push_cast at h
  rw [h]
  field_simp

theorem exists_crossoverArcCenterIntensityRatio_regularLikelihood
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    ∃ c : ℝ, 0<c ∧
      CrossoverRankOneRegularLikelihoodLimit zero_lt_one le_rfl τ (fun _ ↦ 0) 0 (by norm_num) l k c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop
        (𝓝 (Real.exp (crossoverReferenceLowerAngularLimit 0 τ)*c)) := by
  have hBulk : (1:ℝ)≤1-‖(0:ℂ)‖^2 := by norm_num
  let a (_ : ℕ) := (0:ℂ)
  let z := crossoverReferenceLowerAngularLimit 0 τ
  let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  have hS : 0<S := by change 0<3*τ/2; positivity
  have hAsp : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ) := by simpa using hRatio
  have hWindow : ∀ᶠ n in atTop, ((l n+1:ℕ):ℝ)≤(τ+1)*(k n+1:ℝ) := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
    simpa using (div_le_iff₀ (by positivity : 0<(k n+1:ℝ))).mp hn
  obtain ⟨r,c,hr,hc,hLaw,H⟩ := exists_tendsto_crossoverRankOneExactRadialWindingIntegral_varying_withLikelihood
    zero_lt_one le_rfl hτ a 0 tendsto_const_nhds hBulk (fun _ ↦ hBulk) l k hl hk hLen hAsp
  obtain ⟨r₀,hr₀,H₀⟩ := exists_tendsto_crossoverRankOnePinnedWindingDifference
    zero_lt_one le_rfl (show 0≤τ+1 by positivity) l k a hk hLen (fun _ ↦ hBulk) hWindow
  obtain ⟨r₁,hr₁,N,H₁⟩ := exists_crossoverRankOnePhysicalRegularWindingIntegral_eq zero_lt_one le_rfl
  let ρ := min r (min r₀ r₁)
  have hρ : 0<ρ := lt_min hr (lt_min hr₀ hr₁)
  have hExact := H hρ (min_le_left _ _) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ measurable_const)
    continuous_const (fun _ _ _ _ _ ↦ tendsto_const_nhds) zero_le_one (fun _ _ ↦ (norm_one (α:=ℂ)).le)
  have := isProbabilityMeasure_crossoverRankOnePalmProfileLaw hS
  have hUnit : crossoverRankOneContinuumWindingIntegral S (fun _ ↦ 1)=1 := by
    have h := crossoverRankOneContinuumWindingIntegral_eq_palmProfileLaw S hS (fun _ ↦ 1) continuous_const
      zero_le_one (fun _ ↦ (norm_one (α:=ℂ)).le)
    simpa using h
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,mul_one] at hExact
  change Tendsto _ atTop (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral S (fun _ ↦ 1))) at hExact
  rw [hUnit,mul_one,← Complex.ofReal_exp,← Complex.ofReal_mul] at hExact
  have hReg : Tendsto (fun n ↦ crossoverRankOnePhysicalRegularWindingIntegral (l n) ρ (k n) 0 (fun _ ↦ 1))
      atTop (𝓝 ((Real.exp z*c:ℝ):ℂ)) := by
    apply hExact.congr'
    filter_upwards [hk.eventually_ge_atTop N] with n hn
    exact (H₁ (k n) hn (l n) (hLen n) 0 hBulk ρ
      ((min_le_right _ _).trans (min_le_right _ _)) (fun _ ↦ 1) measurable_const).symm
  have hErr := H₀ hρ ((min_le_right _ _).trans (min_le_left _ _)) (fun _ _ ↦ 1)
    (fun _ ↦ measurable_const) zero_le_one (fun _ _ ↦ (norm_one (α:=ℂ)).le)
  have hSum := hErr.add hReg
  simp only [sub_add_cancel,zero_add,a] at hSum
  have hReal := Complex.continuous_re.continuousAt.tendsto.comp hSum
  refine ⟨c,hc,hLaw,hReal.congr' ?_⟩
  filter_upwards [eventually_crossoverArcCenterIntensityRatio_eq_unitTest l k hk hLen] with n hn
  exact (congrArg Complex.re hn).symm

end NHBandPoisson
