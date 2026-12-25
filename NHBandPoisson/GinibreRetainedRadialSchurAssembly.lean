module

public import NHBandPoisson.GinibreRetainedSchurPointwiseAssembly

/-! Reordering the translated radial and Schur integrations retains
the same physical source and exact normalization factors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "T[" k "]" => (FlagLowerEntry (k+1)→ℂ)

set_option maxHeartbeats 8400000 in
theorem ginibreRetainedRadialSchurAssembly {k l : ℕ}
    (hL : 3≤l+1) (x : X[k,l]) (a : ℂ) (u : F[k]→ℂ)
    {W : ℝ} (hW : 0<W) (n : ℕ) (Y : J[l]→G[k])
    (ν : Measure (J[l]→M[k])) [SFinite ν] :
    let N := W*(l+1:ℝ)
    let z (j : F[k]) := a+((Real.sqrt N)⁻¹:ℝ)*u j
    let q : ℝ := ‖a‖^2
    let B := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
    let A (t : T[k]) := schurFlagUpperOfSpectral z t
    let w (t : T[k]) := Real.exp (-W*(ginibreSchurMassCost B (A t)-q*ginibreSchurMassCost B (1:M[k])))
    let V (t : T[k]) := ginibreRingPhysicalSchurTriangularWeight x a z W t
    let Q := ginibreGramBlockAmplitude B
    let Qperp := ginibreGramBlockComplement B
    let S (r : J[l]→M[k]) (t : T[k]) := ginibreRingSpecialRadialFactor z (A t) Q Qperp
      (fun i ↦ r i-ginibreRingRadialShift z Y i) Y
    let m : ℂ := (ginibreWishartTiltMass W (k+1) n).toReal
    let c : ℝ := ((l+1:ℝ)*W/Real.pi)^(Fintype.card (FlagLowerEntry (k+1)))
    let Δ := (ginibreTangentFourierDeterminant l q:ℂ)^(Fintype.card (F[k]×F[k]))
    Integrable (fun p : (J[l]→M[k])×T[k] ↦ (V p.2:ℂ)*S p.1 p.2) (ν.prod volume) →
    Δ≠0 →
      (c:ℂ)*((Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ)):ℂ)*
        ∫ t : T[k],(w t:ℂ)*(ginibreRingRadialReplacementPrefactor W n z Y*
          ∫ r,S r t ∂ν)) =
      Δ*(m^(l+1)*ginibreRingOrdinaryAngularFactor W n q Y*
        Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)*
        ∫ r,ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂ν) := by
  intro N z q B A w V Q Qperp S m c Δ hI hΔ
  let e : ℂ := Real.exp (-W*q*(k+1:ℝ)*(l+1:ℝ))
  let f := ginibreRingRadialReplacementPrefactor W n z Y
  let g := m^(l+1)*ginibreRingOrdinaryAngularFactor W n q Y*
    Complex.exp (ginibreCenteredMicroscopicTrace a u W Y)
  let F (p : (J[l]→M[k])×T[k]) := (V p.2:ℂ)*S p.1 p.2
  have hPoint (t : T[k]) : e*(w t:ℂ)*f=g*(V t:ℂ) :=
    ginibreRetainedSchurPointwisePhysicalAssembly hL x a u hW n Y t
  have hShift (t : T[k]) : A t=a • (1:M[k])+schurFlagUpperOfSpectral (fun i ↦ z i-a) t := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [A,schurFlagUpperOfSpectral]
      ring
    · simp [A,schurFlagUpperOfSpectral,h]
  have hCanonical (r : J[l]→M[k]) : ginibreCanonicalShiftedSchurIntegral a z W x r Y=
      ((c:ℂ)/Δ)*(∫ t : T[k],F (r,t)) := by
    unfold ginibreCanonicalShiftedSchurIntegral ginibreCanonicalShiftedSchurIntegrand
    simp_rw [← hShift]
    change (c:ℂ)*(∫ t : T[k],(V t:ℂ)*(S r t/Δ))=_
    simp_rw [div_eq_mul_inv,← mul_assoc,← show ∀ t,F (r,t)=(V t:ℂ)*S r t from fun _ ↦ rfl,
      integral_mul_const]
    ring
  have hLeft : e*(∫ t : T[k],(w t:ℂ)*(f*∫ r,S r t ∂ν))=
      g*(∫ t : T[k],∫ r,F (r,t) ∂ν) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    simp only [← mul_assoc,hPoint,integral_const_mul,F]
  have hFubini : (∫ t : T[k],∫ r,F (r,t) ∂ν)=(∫ r,(∫ t : T[k],F (r,t)) ∂ν) :=
    (integral_prod_symm F hI).symm.trans (integral_prod F hI)
  have hRight : (∫ r,ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂ν)=
      ((c:ℂ)/Δ)*(∫ r,(∫ t : T[k],F (r,t)) ∂ν) := by
    simp_rw [hCanonical,integral_const_mul]
  change (c:ℂ)*(e*∫ t : T[k],(w t:ℂ)*(f*∫ r,S r t ∂ν)) =
    Δ*(g*∫ r,ginibreCanonicalShiftedSchurIntegral a z W x r Y ∂ν)
  rw [hLeft,hFubini,hRight]
  have hCancel : Δ*((c:ℂ)/Δ)=(c:ℂ) := by rw [mul_comm,div_mul_cancel₀ _ hΔ]
  calc
    _ = (Δ*((c:ℂ)/Δ))*g*(∫ r,(∫ t : T[k],F (r,t)) ∂ν) := by rw [hCancel]; ring
    _ = _ := by ring

end NHBandPoisson
