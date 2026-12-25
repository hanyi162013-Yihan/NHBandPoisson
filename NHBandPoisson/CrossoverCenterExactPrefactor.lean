module

public import NHBandPoisson.CrossoverCenterPrefactorAssembly
public import NHBandPoisson.CrossoverCenterStirlingCorrection
public import NHBandPoisson.GinibreCompactDenseUnits

/-! The finite radial and compact normalizers can be kept in their
exact factorial form when taking the center prefactor limit. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6200000 in
theorem tendsto_crossoverCenterPrefactor_with_completeProfileCorrections
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) (c : ℝ) :
    let d := k+1
    let L n := l n+1
    let N n := W n * L n
    let m n := W n-d
    let T := crossoverBrownianTime τ
    let P := Real.exp (τ*crossoverPositivePressure k 0) *
      (Real.exp (-τ*(d:ℝ)^3/2)*Real.exp (τ*((-14*(d:ℝ)^3+7*(d:ℝ))/48+(d:ℝ)^3/2)))
    let h := ((c*(2*Real.pi*T)^((d:ℝ)^2/2)*P:ℝ):ℂ)*ginibreUnitarySpectralHeat d T 1
    let E n := ((L n:ℝ)*ginibreFlatLogFactorialError (W n) d-
      ginibreFlatLogFactorialError (N n) d)+
      (ginibreFlatLogFactorialError (m n*L n) d-(L n:ℝ)*ginibreFlatLogFactorialError (m n) d)
    Tendsto (fun n ↦ ((Real.exp (E n):ℝ):ℂ)*
      (((ginibreWishartTiltMass (W n) d (m n)).toReal:ℂ)^(L n)*
        ginibreFlatCompactNormalization (L n) d (m n)/(ginibreDenseMoment (N n-d) d (N n):ℂ)*
        (((m n:ℝ)/(W n:ℝ))^((d:ℝ)^2*(l n:ℝ)/2)*
          crossoverCenterWishartMomentPolynomial d d (W n:ℝ)⁻¹^(L n):ℝ))*h)
      atTop (𝓝 (crossoverCompactPrefactor (k+1) τ c)) := by
  intro d L N m T P h E
  have hW' : Tendsto W atTop atTop :=
    tendsto_atTop.2 fun j ↦ (hWidth.eventually_ge_atTop (j:ℝ)).mono fun n hn ↦ by exact_mod_cast hn
  have hE : Tendsto E atTop (𝓝 0) := tendsto_crossoverCenterStirlingCorrections_cancel d L W
    (.of_forall fun n ↦ Nat.succ_pos (l n)) hW' (by simpa only [L,Nat.cast_add,Nat.cast_one] using hRatio)
  have hExp := ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto).comp hE
  simp only [Function.comp_apply,Real.exp_zero,Complex.ofReal_one] at hExp
  have hLim := hExp.mul (tendsto_crossoverCenterPrefactor_with_radial_normalizations k l W hl hW hWidth hRatio c)
  rw [one_mul] at hLim
  refine hLim.congr fun n ↦ ?_
  have hDense : ((ginibreWishartTiltMass (W n) d (m n)).toReal:ℂ)^(L n)*
      ginibreFlatCompactNormalization (L n) d (m n)=
        (ginibreDenseMoment (m n*L n) d (N n):ℂ) :=
    ginibreOrdinaryCompact_denseUnits (m n) (l n) d (hW n)
  rw [hDense]
  simp only [Function.comp_apply,d,L,N,m,h,P,T,Nat.cast_add,Nat.cast_one,
    Complex.ofReal_mul,Complex.ofReal_div,mul_assoc]

end NHBandPoisson
