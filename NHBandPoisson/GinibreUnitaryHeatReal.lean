module

public import NHBandPoisson.GinibreUnitaryHeatLocal
public import NHBandPoisson.GinibreUnitaryHeatNormalization
public import NHBandPoisson.GinibreUnitaryRegularHaar
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Half-integral Weyl shifts give real lattice signs. The wrapped
formula, Haar regularity and continuity make the matrix kernel real. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "A" => AddCircle (2*Real.pi)
local notation "U" => ComplexUnitary F
local notation "κ" => ginibreWeylFrequencyCenter k

def ginibreWeylLiftSign (k : ℕ) (n : ℤ) : ℝ := (-1:ℝ)^(-((k:ℤ)-1)*n)

theorem ginibreWeylLiftPhase (x : ℝ) (n : ℤ) :
    ginibreGaussianPhase (x-2*Real.pi*(n:ℝ)) κ =
      ginibreGaussianPhase κ x * (ginibreWeylLiftSign k n:ℂ) := by
  unfold ginibreWeylLiftSign ginibreGaussianPhase
  rw [Complex.ofReal_zpow,Complex.ofReal_neg,Complex.ofReal_one,
    ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  unfold ginibreWeylFrequencyCenter
  push_cast
  ring

private def ginibreWeylRealWrappedTerm (t : ℝ) (θ : F → ℝ) (z : F → ℤ) : ℝ :=
  let y := ginibreWeylHeatAngleLift θ z
  (∏ i : F, ginibreWeylLiftSign k (z i)*Real.exp (-(y i/Real.sqrt t)^2/2)) *
    (Matrix.vandermonde fun i : F ↦ y i/Real.sqrt t).det

private theorem ginibreWeylHeatWrappedTerm_phase (t : ℝ) (θ : F → ℝ) (z : F → ℤ) :
    ginibreWeylHeatWrappedTerm t θ z =
      ((∏ _ : FlagLowerEntry k, Complex.I)*(∏ i : F, ginibreGaussianPhase κ (θ i))) *
        (ginibreWeylRealWrappedTerm t θ z:ℂ) := by
  let y := ginibreWeylHeatAngleLift θ z
  let r := Real.sqrt t
  have hD : (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det =
      (∏ _ : FlagLowerEntry k, Complex.I) *
        ((Matrix.vandermonde fun i : F ↦ y i/r).det:ℂ) := by
    rw [det_ginibreVandermonde_pairs,det_ginibreVandermonde_pairs]
    simp only [← mul_sub,Finset.prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_sub]
  have hP (i : F) : ginibreGaussianPhase (y i) κ =
      ginibreGaussianPhase κ (θ i) * (ginibreWeylLiftSign k (z i):ℂ) :=
    ginibreWeylLiftPhase (k:=k) (θ i) (z i)
  unfold ginibreWeylHeatWrappedTerm ginibreWeylRealWrappedTerm
  change ((∏ i : F, ginibreGaussianPhase (y i) κ *
    (Real.exp (-(y i/r)^2/2):ℂ)) *
      (Matrix.vandermonde fun i : F ↦ Complex.I*((y i/r:ℝ):ℂ)).det) = _
  rw [hD,Complex.ofReal_mul,Complex.ofReal_prod]
  simp_rw [hP,Complex.ofReal_mul,Finset.prod_mul_distrib]
  ac_rfl

private theorem ginibreHeatAngleReadout_im_eq_zero_of_regular
    (t : ℝ) (ht : 0<t) (θ : F → ℝ)
    (hinj : Function.Injective (fun i : F ↦ (AddCircle.toCircle (θ i:A):ℂ))) :
    (ginibreHeatAngleReadout t θ).im=0 := by
  let z (i : F) := (AddCircle.toCircle (θ i:A):ℂ)
  let N := (∏ j : F, (j.val.factorial:ℝ))
  let J := ∏ _ : FlagLowerEntry k, Complex.I
  let P := ∏ i : F, ginibreGaussianPhase κ (θ i)
  let v := (Matrix.vandermonde θ).det
  let s := ginibreUnitaryWrapSinc θ
  let L := N*v*s
  let c := ∏ i : F, (Real.sqrt (2*Real.pi)/Real.sqrt t)*((Real.sqrt t)⁻¹)^i.val
  let R := Real.exp (t*ginibreWeylZeroEnergy k/2)*c*
    (∑' n : F → ℤ, ginibreWeylRealWrappedTerm t θ n)
  have hN : (N:ℂ) ≠ 0 := by
    have h : 0<N := Finset.prod_pos (fun i _ ↦ by exact_mod_cast i.val.factorial_pos)
    exact_mod_cast h.ne'
  have hJ : J≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Complex.I_ne_zero)
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ Complex.exp_ne_zero _)
  have hAngle (x : ℝ) : (AddCircle.toCircle (x:A):ℂ) = Complex.exp (Complex.I*(x:ℂ)) := by
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul,Circle.coe_exp,mul_comm]
  have hDet : (N:ℂ)*(Matrix.vandermonde z).det = (J*P)*(L:ℂ) := by
    unfold z
    simp_rw [hAngle]
    rw [det_ginibreUnitaryEigenangle_vandermonde_phase]
    have hV : (Matrix.vandermonde fun i : F ↦ (θ i:ℂ)).det=(v:ℂ) := by
      unfold v
      rw [det_ginibreVandermonde_pairs,det_ginibreVandermonde_pairs,Complex.ofReal_prod]
      simp only [Complex.ofReal_sub]
    rw [hV]
    change (N:ℂ)*(J*P*(v:ℂ)*(s:ℂ))=_
    simp only [L,Complex.ofReal_mul]
    ring
  have hL : (L:ℂ)≠0 := by
    have he := mul_ne_zero hN (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    rw [hDet] at he
    intro h
    exact he (by simp [h])
  have hC : ginibreWeylHeatWrappedScale k t=(c:ℂ) := by
    unfold c ginibreWeylHeatWrappedScale
    rw [Complex.ofReal_prod]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  have he := ginibreUnitarySpectralHeat_wrapped t ht θ
  change ((∏ j : F, (j.val.factorial:ℂ))*(Matrix.vandermonde z).det)*ginibreHeatAngleReadout t θ = _ at he
  have hNcast : (∏ j : F, (j.val.factorial:ℂ))=(N:ℂ) := by unfold N; push_cast; rfl
  rw [hNcast,hDet,hC] at he
  simp_rw [ginibreWeylHeatWrappedTerm_phase t θ] at he
  change (J*P)*(L:ℂ)*ginibreHeatAngleReadout t θ =
    ((Real.exp (t*ginibreWeylZeroEnergy k/2):ℂ)*(c:ℂ))*
      (∑' n : F → ℤ, (J*P)*(ginibreWeylRealWrappedTerm t θ n:ℂ)) at he
  rw [tsum_mul_left,← Complex.ofReal_tsum] at he
  have hReal : (L:ℂ)*ginibreHeatAngleReadout t θ=(R:ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero hJ hP)
    simp only [R,Complex.ofReal_mul]
    calc
      _ = (J*P)*(L:ℂ)*ginibreHeatAngleReadout t θ := by ring
      _ = _ := he.trans (by ring)
  have hIm := congrArg Complex.im hReal
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hIm
  exact (mul_eq_zero.mp hIm).resolve_left (by exact_mod_cast hL)

theorem ginibreUnitarySpectralHeat_im_eq_zero (t : ℝ) (ht : 0<t) (u : U) :
    (ginibreUnitarySpectralHeat k t u).im=0 := by
  let H := complexUnitaryHaar F
  have hAE : (fun g : U ↦ (ginibreUnitarySpectralHeat k t g).im) =ᵐ[H] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [ae_complexUnitaryHaar_charpoly_separable k] with g hg
    obtain ⟨V,z,hz,hZn,hg⟩ := ginibreUnitary_exists_orderedDiagonalization_of_simple g hg
    let w (i : F) : Circle := ⟨z i,mem_sphere_zero_iff_norm.mpr (hZn i)⟩
    let θ (i : F) := Complex.arg (z i)
    have hθ (i : F) : (AddCircle.toCircle (θ i:A):ℂ)=z i := by
      rw [AddCircle.toCircle_apply_mk,div_self (by positivity),one_mul]
      exact congrArg Subtype.val (Circle.exp_arg (w i))
    have hDiag : g=V*ginibreAngleDiagonalUnitary (fun i ↦ (θ i:A))*V⁻¹ := by
      apply Subtype.ext
      change g.val=V.val*(Matrix.diagonal (fun i ↦ (AddCircle.toCircle (θ i:A):ℂ)))*V.valᴴ
      simp_rw [hθ]
      exact hg
    change (ginibreUnitarySpectralHeat k t g).im=0
    rw [hDiag,ginibreUnitarySpectralHeat_conj t ht]
    exact ginibreHeatAngleReadout_im_eq_zero_of_regular t ht θ
      (by intro i j h; exact hz ((hθ i).symm.trans (h.trans (hθ j))))
  let : H.IsOpenPosMeasure := by
    dsimp only [H]
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  have hc : Continuous (fun g : U ↦ (ginibreUnitarySpectralHeat k t g).im) :=
    Complex.continuous_im.comp (ginibreUnitarySpectralHeat k t).continuous
  exact congrFun ((hc.ae_eq_iff_eq H continuous_const).mp hAE) u

theorem ginibreUnitarySpectralHeat_eq_re (t : ℝ) (ht : 0<t) (u : U) :
    ginibreUnitarySpectralHeat k t u = ((ginibreUnitarySpectralHeat k t u).re:ℂ) := by
  apply Complex.ext
  · simp
  · rw [ginibreUnitarySpectralHeat_im_eq_zero t ht,Complex.ofReal_im]

end NHBandPoisson
