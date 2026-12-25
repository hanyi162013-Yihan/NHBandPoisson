module

public import NHBandPoisson.CrossoverShiftedSchurAngularWeight
public import NHBandPoisson.CrossoverCenterExactRegularPin
public import NHBandPoisson.GinibreRetainedSchurPointwiseAssembly

/-! The phase split in the bulk mark agrees with the complex orbital
weight. The finite width change in the microscopic source is explicit. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "G" => ComplexUnitary F

theorem ginibreCenteredMicroscopicTrace_eq_rescale_shiftedRadialExponent
    {W : ℝ} (hW : W≠k) (a : ℂ) (d : F→ℂ) (hd : (diagonal d).trace=0)
    (Y : J→G) (hUnit : ∀ i,IsUnit (ginibreRingRadialAngularFactor Y i).det) :
    ginibreCenteredMicroscopicTrace a d W Y =
      ((W/(W-k):ℝ):ℂ)*crossoverSchurShiftedRadialExponent a d W Y := by
  have hScalar (i : J) :
      (ginibreRingRadialShift (fun _ ↦ a) Y i).trace =
        (‖a‖^2:ℝ) • ((ginibreRingRadialAngularFactor Y i)⁻¹).trace := by
    simpa using trace_ginibreRingRadialShift_microscopic a 0 d Y i (hUnit i)
  unfold ginibreCenteredMicroscopicTrace crossoverSchurShiftedRadialExponent
  simp only [hd,star_zero,mul_zero,add_zero,sub_zero,← hScalar]
  rw [← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr hW)]

set_option maxHeartbeats 3900000 in
theorem exists_bulkOrbitalAngularPhase_split (k : ℕ) :
    ∃ R>0,∀ {l n : ℕ},3≤l+1 → ∀ (q : ℝ) (u : ComplexUnitary (Fin k)) (ξ : Fin (l+1)→Matrix (Fin k) (Fin k) ℂ)
      (hξ : ∀ i,(ξ i).IsHermitian), (∀ i,‖ξ i‖≤R) →
      let γ (i : Fin (l+1)) := ginibreHermitianExponential (ξ i) (hξ i)
      ginibreOrderedFinProduct γ=1 →
      let W := k+n
      let Y := ginibreClosedHeightReadout u γ
      let ψ := ginibreCyclicOrdinaryAngularAction (finRotate (l+1)).symm (W:ℝ) q ξ
      ginibreRingOrdinaryAngularFactor W n q Y =
        (Real.exp ψ.re:ℂ)*compactPhaseCharacter 1 ψ.im := by
  obtain ⟨R,hR,hOrd⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq k
  refine ⟨R,hR,?_⟩
  intro l n hL q u ξ hξ hSize γ hClose W Y ψ
  have hRot (i : Fin (l+1)) : Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i) :=
    ginibreClosedHeightReadout_rotate u γ hClose i
  let p := (finRotate (l+1)).symm
  have hSite (i : Fin (l+1)) : ginibreRingRadialAngularFactor Y i=ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i) :=
    ginibreRingRadialAngularFactor_eq_exponentialDeviation hL Y ξ hξ hRot i
  have h := hOrd p W (show k≤W by unfold W; omega) q ξ hSize
  rw [show W-k=n from by unfold W; omega] at h
  have he : Complex.exp ψ=ginibreRingOrdinaryAngularFactor W n q Y := by
    unfold ginibreRingOrdinaryAngularFactor
    simpa only [hSite,Complex.ofReal_natCast] using h
  exact he.symm.trans (complexExp_eq_re_mul_compactPhaseCharacter ψ)

end NHBandPoisson
