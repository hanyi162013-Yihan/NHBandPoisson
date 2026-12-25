module

public import NHBandPoisson.InverseOverlapRowShare
public import NHBandPoisson.PinnedRowMassMoment

/-! Uniform positivity at a fixed width from the scalar pin and a
fractional moment of the exterior neighborhood mass. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

variable {W ℓ : ℕ}

noncomputable def inverseOverlapRowDensity (i : Site W ℓ) (z : ℂ) : ℝ≥0∞ :=
  boxRowMarkedDensity (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) i
    (fun p ↦ ENNReal.ofReal (3*inverseOverlapRowShare Adjacent p.2 p.1 i)) z

set_option maxHeartbeats 1100000 in
theorem inverseOverlapRowDensity_lower_of_mass_event (hW : 0<W)
    (i : Site W ℓ) (z : ℂ) (hz : ‖z‖≤1) {R : ℝ} (hR : 0<R) :
    let μ := Measure.pi (fun _ : BoxRowExterior (fun p : Site W ℓ × Site W ℓ ↦ Adjacent p.1.1 p.2.1) i ↦ entryLaw W)
    ENNReal.ofReal ((Real.exp (-3*(W:ℝ))/Real.pi)*(3/R))*μ {x | pinnedExteriorRowMass i z x≤R}≤
      inverseOverlapRowDensity i z := by
  let P : BoxEntrySupport W ℓ := fun p ↦ Adjacent p.1.1 p.2.1
  let X := BoxRowExterior P i → ℂ
  let μ : Measure X := Measure.pi (fun _ ↦ entryLaw W)
  let ν := Measure.pi (fun _ : BoxRowColumns P i ↦ entryLaw W)
  let S : Set X := {x | pinnedExteriorRowMass i z x≤R}
  let A := assembleBoxRowExterior P i
  let e : BoxRowColumns P i ↪ Site W ℓ := Function.Embedding.subtype (fun j ↦ P (i,j))
  let H (p : ℂ × BandMatrix W ℓ) := ENNReal.ofReal (3*inverseOverlapRowShare Adjacent p.2 p.1 i)
  let b := ENNReal.ofReal ((Real.exp (-3*(W:ℝ))/Real.pi)*(3/R))
  let G (x : X) := gaussianRowMarkedIntensity W (A x) z i e H
  have hS : MeasurableSet S := measurableSet_le (measurable_pinnedExteriorRowMass i z) measurable_const
  have hF (x : X) (hx : x∈S) : b≤G x := by
    let F := pinnedExteriorRowMass i z x
    have hF₁ : 1≤F := one_le_pinnedExteriorRowMass i z x
    let d := 3*(W:ℝ)
    have hd : 0<d := by unfold d; positivity
    have hVar : gaussianRowSpectralVariance ((6*(W:ℝ≥0))⁻¹) (A x) z i e=F/d := by
      rw [gaussianRowSpectralVariance_eq_rowNorm_sq hW,gaussianRowNorm_sq]
      rfl
    have hH (y : BoxRowColumns P i → ℂ) :
        H (z,addGaussianRow (A x) i e y)=H (z,A x) := by
      unfold H inverseOverlapRowShare
      dsimp only
      rw [pinnedRowCandidate_addGaussianRow]
    unfold G gaussianRowMarkedIntensity
    dsimp only
    rw [hVar]
    simp_rw [hH]
    rw [lintegral_const,measure_univ,mul_one]
    have hExp : Real.exp (-d)≤Real.exp (-‖z‖^2/(F/d)) := by
      apply Real.exp_le_exp.mpr
      have hD : 0<F/d := div_pos (by linarith) hd
      apply (le_div_iff₀ hD).mpr
      rw [show -d*(F/d)= -F by field_simp]
      have hZ : ‖z‖^2≤1 := by nlinarith only [hz,norm_nonneg z, sq_nonneg (‖z‖-1)]
      linarith
    have hShare : 3/R≤3*inverseOverlapRowShare Adjacent (A x) z i := by
      have hF : F≤R := hx
      have hOne : 0<F := by linarith
      have q := one_div_le_one_div_of_le hOne hF
      have h := inverseOverlapRowShare_ge_inv_rowMass Adjacent (A x) z i
      exact mul_le_mul_of_nonneg_left ((by simpa only [one_div] using q : R⁻¹≤F⁻¹).trans h)
        (by norm_num)
    unfold b
    rw [show -3*(W:ℝ)= -d by unfold d; ring, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hExp Real.pi_pos.le))
      (ENNReal.ofReal_le_ofReal hShare)
  change b*μ S≤∫⁻ x, G x ∂μ
  calc
    _ = ∫⁻ _ in S, b ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ x in S, G x ∂μ := setLIntegral_mono' hS hF
    _ ≤ _ := setLIntegral_le_lintegral _ _

set_option maxHeartbeats 900000 in
theorem exists_inverseOverlapRowDensity_lower_fixedWidth {δ : ℝ}
    (hδ : 0<δ) (hδ' : δ<1) (W : ℕ) (hW : 0<W) :
    ∃ c : ℝ, 0<c ∧ ∀ ℓ : ℕ, 4≤ℓ → ∀ (i : Site W ℓ) (z : ℂ), z∈bulk δ →
      ENNReal.ofReal c ≤ inverseOverlapRowDensity i z := by
  obtain ⟨p,hp,C,hC,hMoment⟩ := exists_pinnedExteriorRowMass_moment hδ hδ'.le
  let M := C*(W:ℝ)^41
  let R := (2*M)^(1/p)
  have hM : 0<M := by unfold M; positivity
  have hR : 0<R := Real.rpow_pos_of_pos (by positivity) _
  have hRp : R^p=2*M := by
    unfold R
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  let b := (Real.exp (-3*(W:ℝ))/Real.pi)*(3/R)
  refine ⟨b/2,by unfold b; positivity,?_⟩
  intro ℓ hℓ
  obtain ⟨m,rfl⟩ : ∃ m, ℓ=m+3 := ⟨ℓ-3,by omega⟩
  intro i z hz
  have hz' : ‖z‖≤1 := by
    have h : ‖z‖^2≤1-δ := hz
    nlinarith only [h,norm_nonneg z,hδ]
  let μ := Measure.pi (fun _ : BoxRowExterior
    (fun p : Site W (m+3) × Site W (m+3) ↦ Adjacent p.1.1 p.2.1) i ↦ entryLaw W)
  have hProb := half_le_measure_mass_le_of_moment μ (measurable_pinnedExteriorRowMass i z) hp hR hRp.ge
    (hMoment W hW m i z hz)
  rw [show b/2=b*(1/2:ℝ) by ring,ENNReal.ofReal_mul (by unfold b; positivity)]
  exact (mul_le_mul' le_rfl hProb).trans (inverseOverlapRowDensity_lower_of_mass_event hW i z hz' hR)

end NHBandPoisson
