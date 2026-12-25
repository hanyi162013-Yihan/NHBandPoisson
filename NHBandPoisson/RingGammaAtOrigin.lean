module

public import NHBandPoisson.RingGammaDensityRegularity

/-! The marked row intensity is exactly the unit planar density at the
origin. The exact fiber representation takes the same value there. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace NHBandPoisson

variable {W ℓ : ℕ}

set_option maxHeartbeats 1500000 in
theorem tendsto_ringMarkedDensity_one_at_zero (hW : 0<W) (hℓ : 0<ℓ) :
    Tendsto (fun z : ℂ ↦
      (boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z).toReal)
      (𝓝 0) (𝓝 (1/Real.pi)) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let σ : ℝ≥0 := (6*(W:ℝ≥0))⁻¹
  let c : ℝ := 2*(σ:ℝ)
  let g (z : ℂ) := Real.exp (-‖z‖^2/c)/Real.pi
  have hσ : 0<σ := by
    unfold σ
    positivity
  have hc : 0<c := by unfold c; positivity
  have hv (z : ℂ) (i : Site W ℓ) (x : BoxRowExterior P i → ℂ) :
      c≤2*(exteriorRowComponentVariance P z i x : ℝ) := by
    let j : BoxRowColumns P i := ⟨i,by exact Or.inl rfl⟩
    have h : σ≤exteriorRowComponentVariance P z i x := by
      unfold exteriorRowComponentVariance gaussianRowActionVariance
      calc
        σ = σ*‖pinnedRowCandidate (assembleBoxRowExterior P i x) z i j.val‖₊^2 := by
          simp [j]
        _ ≤ _ := Finset.single_le_sum
          (f := fun a : BoxRowColumns P i ↦ σ*‖pinnedRowCandidate (assembleBoxRowExterior P i x) z i a.val‖₊^2)
          (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    change 2*(σ:ℝ)≤2*(exteriorRowComponentVariance P z i x:ℝ)
    gcongr
  have hLow (z : ℂ) (i : Site W ℓ) : ENNReal.ofReal (g z)≤boxRowMarkedDensity P i (fun _ ↦ 1) z := by
    unfold boxRowMarkedDensity gaussianRowMarkedIntensity
    simp only [lintegral_const,measure_univ,mul_one]
    change ENNReal.ofReal (g z)≤∫⁻ x : BoxRowExterior P i → ℂ,
      ENNReal.ofReal (Real.exp (-‖z‖^2/(2*(exteriorRowComponentVariance P z i x:ℝ)))/Real.pi)
      ∂Measure.pi (fun _ ↦ entryLaw W)
    calc
      _ = ∫⁻ _ : BoxRowExterior P i → ℂ, ENNReal.ofReal (g z) ∂Measure.pi (fun _ ↦ entryLaw W) := by
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        apply ENNReal.ofReal_le_ofReal
        unfold g
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        apply Real.exp_le_exp.mpr
        rw [neg_div,neg_div,neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hc (hv z i x)
  have hLo (z : ℂ) : g z ≤ (boxMarkedDensity P (fun _ ↦ 1) z).toReal := by
    have h : ENNReal.ofReal (g z)≤boxMarkedDensity P (fun _ ↦ 1) z := by
      unfold boxMarkedDensity
      refine (?_ : ENNReal.ofReal (g z) =
        ((W*ℓ:ℕ):ℝ≥0∞)⁻¹*(∑ _ : Site W ℓ, ENNReal.ofReal (g z))).le.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLow z i) zero_le)
      rw [Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul,← mul_assoc,
        ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top _),one_mul]
      exact_mod_cast (Nat.mul_pos hW hℓ).ne'
    have hTop : boxMarkedDensity P (fun _ ↦ 1) z≠⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (boxMarkedDensity_one_le P hW hℓ z)
    have hg₀ : 0≤g z := by unfold g; positivity
    simpa only [ENNReal.toReal_ofReal hg₀] using ENNReal.toReal_mono hTop h
  have hHi (z : ℂ) : (boxMarkedDensity P (fun _ ↦ 1) z).toReal≤1/Real.pi := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0≤1/Real.pi)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (boxMarkedDensity_one_le P hW hℓ z)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0=1/Real.pi := by simp [g]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun z ↦ (boxMarkedDensity P (fun _ ↦ 1) z).toReal)
    (g := g) (h := fun _ ↦ 1/Real.pi) _ tendsto_const_nhds hLo hHi
  rw [← hg0]
  exact hg.continuousAt

theorem ringGammaKacRiceDensity_at_zero (hW : 0<W) (hℓ : 4≤ℓ) (hℓ₀ : 0<ℓ) :
    ringGammaKacRiceDensity (firstBandSite hW hℓ₀) 0=ENNReal.ofReal (1/Real.pi) := by
  let i := firstBandSite hW hℓ₀
  let Γ (z : ℂ) := ringGammaKacRiceDensity i z
  let M (z : ℂ) := boxMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) (fun _ ↦ 1) z
  let S : Set ℂ := {z | M z=Γ z}
  have hS : Dense S := Measure.dense_of_ae (ae_ringMarkedDensity_one_eq_ringGammaKacRiceDensity hW hℓ hℓ₀)
  have : (𝓝[S] (0:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hS 0)
  have hMem : ∀ᶠ z in 𝓝[S] (0:ℂ), z∈S := self_mem_nhdsWithin
  have hEq : (fun z ↦ (M z).toReal) =ᶠ[𝓝[S] 0] (fun z ↦ (Γ z).toReal) :=
    hMem.mono fun _ hz ↦ congrArg ENNReal.toReal hz
  have hL := (tendsto_ringMarkedDensity_one_at_zero hW hℓ₀).mono_left (nhdsWithin_le_nhds (s := S))
  obtain ⟨hTop, hΓ⟩ := ringGammaKacRiceDensity_ne_top_continuousAt hW hℓ hℓ₀ (0:ℂ)
  change Γ 0≠⊤ at hTop
  have hR : Tendsto (fun z ↦ (Γ z).toReal) (𝓝[S] 0) (𝓝 (Γ 0).toReal) :=
    hΓ.tendsto.mono_left nhdsWithin_le_nhds
  have he := tendsto_nhds_unique hR (hL.congr' hEq)
  change Γ 0=ENNReal.ofReal (1/Real.pi)
  rw [← ENNReal.ofReal_toReal hTop,he]

end NHBandPoisson
