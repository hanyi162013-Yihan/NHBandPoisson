module

public import NHBandPoisson.GinibreRadialSourceCancellation
public import NHBandPoisson.GinibreTangentPhysicalSchurWeight
public import NHBandPoisson.GinibreOrdinaryAngularWeight
public import NHBandPoisson.GinibreAngularInverseLinear
public import NHBandPoisson.GinibreCanonicalShiftedSchurIntegral

/-! On the retained nonlinear chart the original triangular weight
and the radial prefactor cancel their scalar and linear sources
pointwise, before integration in the Schur variables. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

def ginibreRingOrdinaryAngularFactor {k l : ℕ} (W : ℝ) (n : ℕ) (q : ℝ)
    (Y : J[l]→ComplexUnitary (Fin k)) : ℂ :=
  ∏ i : J[l],(ginibreRingRadialAngularFactor Y i).det^n*
    Complex.exp ((W:ℂ)*(q:ℂ)*(((ginibreRingRadialAngularFactor Y i)⁻¹-
      (1:Matrix (Fin k) (Fin k) ℂ)).trace))

set_option maxHeartbeats 5700000 in
theorem ginibreRetainedSchurPointwisePhysicalAssembly {k l : ℕ}
    (hL : 3≤l+1) (x : X[k,l]) (a : ℂ) (u : F[k]→ℂ)
    {W : ℝ} (hW : 0<W) (n : ℕ) (Y : J[l]→G[k]) (t : FlagLowerEntry (k+1)→ℂ) :
    let N := W*(l+1:ℝ)
    let z (j : F[k]) := a+((Real.sqrt N)⁻¹:ℝ)*u j
    let q : ℝ := ‖a‖^2
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let A := schurFlagUpperOfSpectral z t
    let w := Real.exp (-W*(ginibreSchurMassCost B A-q*ginibreSchurMassCost B (1:M[k])))
    let m : ℂ := (ginibreWishartTiltMass W (k+1) n).toReal
    (Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*(w:ℂ)*ginibreRingRadialReplacementPrefactor W n z Y=
      m^(l+1)*ginibreRingOrdinaryAngularFactor W n q Y*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
        (ginibreRingPhysicalSchurTriangularWeight x a z W t:ℂ) := by
  intro N z q B A w m
  let T := schurFlagUpperOfSpectral (fun j ↦ z j-a) t
  let D := Matrix.diagonal u
  let b : ℂ := (Real.sqrt N:ℂ)*(star a*D.trace+a*star D.trace)
  let Q : ℂ := (W:ℂ)*(q:ℂ)*(((k+1:ℕ):ℂ)*(l+1:ℂ))+b
  let V := ginibreRingPhysicalSchurTriangularWeight x a z W t
  have hRad : Complex.exp (-Q)*ginibreRingRadialReplacementPrefactor W n z Y=
      m^(l+1)*ginibreRingOrdinaryAngularFactor W n q Y*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y) :=
    ginibreRingRadialReplacementPrefactor_centered W n a u Y
  have hTrace : (W:ℂ)*((2*((((l+1:ℕ):ℂ))*a*star T.trace).re:ℝ):ℂ)=b := by
    have he (i : F[k]) : z i-a=(((Real.sqrt N)⁻¹:ℝ):ℂ)*u i := by unfold z; ring
    unfold T
    simp_rw [he]
    exact ginibreMicroscopicSchur_linear_exponent_eq W hW l a u t
  have hw : (w:ℂ)=Complex.exp (-b)*(V:ℂ) := by
    have h := ginibreSchurMassShiftedWeight_eq_physicalSchurTriangularWeight hL x a z W t
    change w=Real.exp (-W*(2*((((l+1:ℕ):ℂ))*a*star T.trace).re))*V at h
    rw [h,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    simp only [neg_mul,hTrace]
  have hScalar : (Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*Complex.exp (-b)=Complex.exp (-Q) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    unfold Q
    push_cast
    ring
  rw [hw,← mul_assoc,hScalar]
  change (Complex.exp (-Q)*(V:ℂ))*ginibreRingRadialReplacementPrefactor W n z Y=_
  rw [mul_right_comm,hRad]

set_option maxHeartbeats 6300000 in
theorem exists_ginibreRetainedSchurPointwiseAssembly (k : ℕ) :
    ∃ r>0, ∀ {l n : ℕ}, 3≤l+1 →
      ∀ (x : X[k,l]) (a : ℂ) (u : F[k]→ℂ)
        (ξ : J[l]→M[k]) (hξ : ∀ i,(ξ i).IsHermitian), (∀ i,‖ξ i‖≤r) →
      ∀ Y : J[l]→G[k],
      (∀ i,Y (finRotate (l+1) i)=Y i*ginibreHermitianExponential (ξ i) (hξ i)) →
      ∀ t : FlagLowerEntry (k+1)→ℂ,
      let W : ℕ := k+1+n
      let N := (W:ℝ)*(l+1:ℝ)
      let z (j : F[k]) := a+((Real.sqrt N)⁻¹:ℝ)*u j
      let q : ℝ := ‖a‖^2
      let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
      let A := schurFlagUpperOfSpectral z t
      let p := (finRotate (l+1)).symm
      let w := Real.exp (-(W:ℝ)*(ginibreSchurMassCost B A-q*ginibreSchurMassCost B (1:M[k])))
      let m : ℂ := (ginibreWishartTiltMass (W:ℝ) (k+1) n).toReal
      (Real.exp (-(W:ℝ)*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*(w:ℂ)*
        ginibreRingRadialReplacementPrefactor W n z Y=
      m^(l+1)*Complex.exp (ginibreCyclicOrdinaryAngularAction p W q ξ)*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
        (ginibreRingPhysicalSchurTriangularWeight x a z W t:ℂ) := by
  obtain ⟨r,hr,HAngular⟩ := exists_exp_ginibreCyclicOrdinaryAngularAction_eq (k+1)
  refine ⟨r,hr,?_⟩
  intro l n hl x a u ξ hξ hCut Y hRot t W N z q B A p w m
  let Γ (i : J[l]) := ginibreRingRadialAngularFactor Y i
  have hξΓ (i : J[l]) : Γ i=ginibreOrdinaryAngularSiteMatrix (ξ (p i)) (ξ i) :=
    ginibreRingRadialAngularFactor_eq_exponentialDeviation hl Y ξ hξ hRot i
  have hAng : Complex.exp (ginibreCyclicOrdinaryAngularAction p W q ξ)=
      ginibreRingOrdinaryAngularFactor W n q Y := by
    have h := HAngular p W (show k+1≤W by unfold W; omega) q ξ hCut
    rw [show W-(k+1)=n by unfold W; omega] at h
    unfold ginibreRingOrdinaryAngularFactor
    simpa only [← hξΓ,Complex.ofReal_natCast] using h
  rw [hAng]
  exact ginibreRetainedSchurPointwisePhysicalAssembly hl x a u
    (Nat.cast_pos.mpr (show 0<W by unfold W; omega)) n Y t

end NHBandPoisson
