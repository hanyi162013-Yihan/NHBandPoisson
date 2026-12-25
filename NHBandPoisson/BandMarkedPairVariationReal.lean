module

public import NHBandPoisson.BandMarkedPairLocalFiniteness
public import NHBandPoisson.BandMarkedPairVariation

/-! The real local-variation estimates for the marked pair density
at almost every fixed spectral gap. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

theorem bandMarkedPairStableGapDensity_variation_real (Spt : BandPairSupport ℓ) (hW : 0<W) (i a : Site W ℓ)
    (z g : ℂ) {R : ℝ} (hR : 0<R) (hScale : ((W*ℓ:ℕ):ℝ)*R^2≤4) {ζ : ℂ} (hζ : ‖ζ‖≤R/2)
    (hMass : (∫⁻ x in ball z R,bandMarkedPairStableGapDensity Spt i a (x,g))≠⊤) :
    let D (x : ℂ) := bandMarkedPairStableGapDensity Spt i a (x,g)
    let M := (∫⁻ x in ball z R,D x).toReal
    let C := gaussianHolomorphicDiskScale R
    (D z).toReal≤C*M ∧
      |(D (z+ζ)).toReal-(D z).toReal|≤124*(‖ζ‖/R)*C*M := by
  let D (x : ℂ) := bandMarkedPairStableGapDensity Spt i a (x,g)
  let M := ∫⁻ x in ball z R,D x
  let C := gaussianHolomorphicDiskScale R
  let c := 124*(‖ζ‖/R)*C
  let E := ENNReal.ofReal c*M
  have hC : 0≤C := gaussianHolomorphicDiskScale_nonneg _
  have hc : 0≤c :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (norm_nonneg ζ) hR.le)) hC
  obtain ⟨h₀,h₁,h₂⟩ := bandMarkedPairStableGapDensity_variation Spt hW i a z g hR hScale hζ
  change D z≤ENNReal.ofReal C*M at h₀
  change D (z+ζ)≤D z+E at h₁
  change D z≤D (z+ζ)+E at h₂
  have hF : ENNReal.ofReal C*M≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass
  have hz : D z≠⊤ := ne_top_of_le_ne_top hF h₀
  have he : E≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMass
  have hZ : D (z+ζ)≠⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz,he⟩) h₁
  have ha := ENNReal.toReal_mono hF h₀
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hz,he⟩) h₁
  have hd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hZ,he⟩) h₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at ha
  rw [ENNReal.toReal_add hz he] at hb
  rw [ENNReal.toReal_add hZ he] at hd
  have hE : E.toReal=c*M.toReal := by
    unfold E
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  rw [hE] at hb hd
  exact ⟨ha,abs_le.mpr ⟨by linarith only [hd],by linarith only [hb]⟩⟩

theorem ae_bandMarkedPairStableGapDensity_finite (Spt : BandPairSupport ℓ) (hW : 0<W) (hReg : BandPairRegularLaw Spt W) (i a : Site W ℓ) :
    ∀ᵐ g : ℂ ∂volume, ∀ z,bandMarkedPairStableGapDensity Spt i a (z,g)≠⊤ := by
  let N : ℝ := ((W*ℓ:ℕ):ℝ)
  let R := (Real.sqrt N+1)⁻¹
  have hN : 0≤N := by dsimp [N]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hScale : N*R^2≤4 := by
    calc
      _ = N/(Real.sqrt N+1)^2 := by simp [R,inv_pow,div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith only [Real.sq_sqrt hN,Real.sqrt_nonneg N])
      _ ≤ _ := by norm_num
  filter_upwards [ae_bandMarkedPairStableGapDensity_locally_finite Spt hW hReg i a] with g hg z
  have h := (bandMarkedPairStableGapDensity_variation Spt hW i a z g hR hScale
    (ζ := 0) (by simpa only [norm_zero] using (by positivity : 0≤R/2))).1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg z R)) h

/-- The two-point part of Lemma 4.2 for a Gaussian band support, including the difference
estimate in the common spectral translation. -/
theorem exists_bandMarkedPairVariation :
    ∃ C>0, ∀ W ℓ : ℕ, 0<W → ∀ Spt : BandPairSupport ℓ,
      BandPairRegularLaw Spt W → ∀ a : Site W ℓ,
      ∃ D : ℂ × ℂ → ℝ≥0∞, Measurable D ∧
        bandRowPairGapMeasure Spt a=((volume : Measure ℂ).prod volume).withDensity D ∧
        ∀ᵐ g : ℂ ∂volume, (∀ z,D (z,g)≠⊤) ∧ ∀ z : ℂ, ∀ R>0, ((W*ℓ:ℕ):ℝ)*R^2≤4 →
          ∀ ζ : ℂ, ‖ζ‖≤R/2 →
          let M := (∫⁻ x in ball z R,D (x,g)).toReal
          (D (z,g)).toReal≤(C/R^2)*M ∧
            |(D (z+ζ,g)).toReal-(D (z,g)).toReal|≤124*(‖ζ‖/R)*(C/R^2)*M := by
  let C := Real.exp 24/(3*Real.pi/8)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro W ℓ hW Spt hReg a
  refine ⟨bandMarkedPairStableGapDensity Spt a a,measurable_bandMarkedPairStableGapDensity Spt a a,
    bandRowPairGapMeasure_eq_withStableDensity Spt hW hReg a a,?_⟩
  filter_upwards [ae_bandMarkedPairStableGapDensity_finite Spt hW hReg a a,
    ae_bandMarkedPairStableGapDensity_locally_finite Spt hW hReg a a] with g hF hM
  refine ⟨hF,?_⟩
  intro z R hR hScale ζ hζ
  have hEq : C/R^2=gaussianHolomorphicDiskScale R := by
    unfold C gaussianHolomorphicDiskScale
    rw [div_div]
    congr 1
    ring
  rw [hEq]
  exact bandMarkedPairStableGapDensity_variation_real Spt hW a a z g hR hScale hζ (hM z R)

end NHBandPoisson
