module

public import NHBandPoisson.JointPhaseFibreMeasurability
public import NHBandPoisson.JointReferenceOverlap

/-! At fixed left and right profiles the marked density is the aligned
Gaussian angle density times a profile factor. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate ENNReal NNReal

namespace NHBandPoisson

variable {W n : ℕ}

theorem blockMass_conj (v : BandVector W (n+1)) :
    blockMass (fun p ↦ conj (v p))=blockMass v := by
  funext b
  simp only [blockMass,Complex.norm_conj]

theorem jointSpectralFibreWeight_mul_mark (W : ℕ) (hW : 0<W)
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j,JointScalarPivot i j → S i j) (z : ℂ) (l r : Fin (n+1) → ℂ)
    (hO : (∑ j,l j*r j)≠0) :
    jointSpectralFibreWeight W S hS z l r * jointProjectiveLineMark W S l r =
      ENNReal.ofReal (jointActiveLineMass S l r/(3*(W:ℝ)*jointNormalizedConstraintVolume S l r))*
        jointProjectedDetFibre W S hS z l r := by
  let M := jointActiveLineMass S l r
  let V := jointNormalizedConstraintVolume S l r
  let a := ‖∑ j,l j*r j‖^2
  have ha : 0<a := sq_pos_of_pos (norm_pos_iff.mpr hO)
  have hM : 0≤M := jointActiveLineMass_nonneg S l r
  have hW₀ : 0≤3*(W:ℝ)*a := by positivity
  have hN : M/(3*(W:ℝ)*a)*(a/V)=M/(3*(W:ℝ)*V) := by
    have h' : a≠0 := ha.ne'
    calc
      _=(M/(3*(W:ℝ)))*(a⁻¹*a)/V := by simp [div_eq_mul_inv,mul_inv_rev]; ring
      _=_ := by rw [inv_mul_cancel₀ h',mul_one,div_div]
  unfold jointSpectralFibreWeight jointProjectiveLineMark
  change ENNReal.ofReal (a/V)*jointProjectedDetFibre W S hS z l r * ENNReal.ofReal (M/(3*(W:ℝ)*a))=_
  rw [mul_comm (ENNReal.ofReal (a/V)*_) _,← mul_assoc,← ENNReal.ofReal_mul (div_nonneg hM hW₀),hN]

noncomputable def pathPhaseProfileFibreFactor (W : ℕ) (u t : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  let hW : 0<W+2 := by omega
  let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
  let S := openJointScalarSupport hW (Nat.succ_pos n)
  let L := pathPhaseLiftVector W (pathPhaseAlignedAmplitude u) ∘ e
  let R := pathPhaseLiftVector W (pathPhaseAlignedAmplitude t) ∘ e
  let T := pathPhaseAmplitudeBasis u t
  let d := ENNReal.ofReal ((2*Real.pi*(pathPhaseEntryVariance W:ℝ))^n)
  ENNReal.ofReal (pathPhaseProfileScale u t/(3*(W+2:ℝ)*jointNormalizedConstraintVolume S L R))*
    (d⁻¹*ENNReal.ofReal (Tᴴ*T).det.re)

set_option maxHeartbeats 2300000 in
theorem openJointMarkedFibre_eq_profileAngle (hW : 0<W+2) (z : ℂ)
    (l r : Fin (OpenJointScalarCount (W+2) (n+1)+1) → ℂ)
    (hl : ∀ j,l j≠0) (hr : ∀ j,r j≠0) (hO : (∑ j,l j*r j)≠0) :
    let e := openJointScalarSiteEquiv (W+2) (n+1) hW (Nat.succ_pos n)
    let S := openJointScalarSupport hW (Nat.succ_pos n)
    let hS := openJointScalarSupport_pivots hW (Nat.succ_pos n)
    let L := fun p ↦ conj (l (e.symm p))
    let R := r ∘ e.symm
    let u := blockMass L
    let t := blockMass R
    let w := pathPhaseBlockAngles L R
    let J := jointSpectralFibreWeight (W+2) S hS z l r
    let Γ := jointProjectiveLineMark (W+2) S l r
    (∀ j,‖w j‖<1) →
      J*Γ=pathPhaseProfileFibreFactor W u t*pathPhaseAngleFibre W u t z w ∧
      J*Γ⁻¹=pathPhaseProfileFibreFactor W u t*
        (pathPhaseAngleFibre W u t z w*ENNReal.ofReal ((pathPhaseAngleInverseMark W u t w)^2)) := by
  intro e S hS L R u t w J Γ hw
  let V := jointNormalizedConstraintVolume S l r
  let M := jointActiveLineMass S l r
  let σ := pathPhaseEntryVariance W
  let d := ENNReal.ofReal ((2*Real.pi*(σ:ℝ))^n)
  let T := pathPhaseAmplitudeBasis u t
  let B := pathPhaseAngleFibre W u t z w
  let F := pathPhaseProfileFibreFactor W u t
  have hu (j : Fin (n+1)) : 0<u j := by
    have h : L (j,0)≠0 := by unfold L; simpa using hl (e.symm (j,0))
    exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le (Finset.single_le_sum
      (f:=fun i : Fin (W+2) ↦ ‖L (j,i)‖^2) (fun _ _ ↦ by positivity) (Finset.mem_univ 0))
  have ht (j : Fin (n+1)) : 0<t j := by
    have h : R (j,0)≠0 := hr (e.symm (j,0))
    exact (sq_pos_of_pos (norm_pos_iff.mpr h)).trans_le (Finset.single_le_sum
      (f:=fun i : Fin (W+2) ↦ ‖R (j,i)‖^2) (fun _ _ ↦ by positivity) (Finset.mem_univ 0))
  have hMass : M=pathPhaseProfileScale u t := by
    have h := jointActiveLineMass_eq_blockProfile (n:=n) hW l r
    change M=pathPhaseProfileScale (blockMass (l ∘ e.symm)) t at h
    have hC : u=blockMass (l ∘ e.symm) := blockMass_conj (l ∘ e.symm)
    rwa [hC]
  have hM : 0<M := hMass ▸ pathPhaseProfileScale_pos u t hu ht
  have hWidth : ((W+2:ℕ):ℝ)=(W+2:ℝ) := by norm_num
  have hSigma : 0<(σ:ℝ) := by exact_mod_cast pathPhaseEntryVariance_pos W
  have hd : d≠0 := (ENNReal.ofReal_pos.mpr (pow_pos (by positivity : 0<2*Real.pi*(σ:ℝ)) _)).ne'
  have hd' : d≠∞ := ENNReal.ofReal_ne_top
  have hV := jointNormalizedConstraintVolume_open_eq_profile hW l r hu ht hw
  have hCoarea := jointProjectedDetFibre_open_eq_aligned hW z l r hl hr hw
  change d*jointProjectedDetFibre (W+2) S hS z l r=ENNReal.ofReal (Tᴴ*T).det.re*B at hCoarea
  have hG : jointProjectedDetFibre (W+2) S hS z l r=(d⁻¹*ENNReal.ofReal (Tᴴ*T).det.re)*B := by
    have h := congrArg (fun x : ℝ≥0∞ ↦ d⁻¹*x) hCoarea
    rwa [← mul_assoc,ENNReal.inv_mul_cancel hd hd',one_mul,← mul_assoc] at h
  have hMark : J*Γ=F*B := by
    unfold J Γ
    rw [jointSpectralFibreWeight_mul_mark (W+2) hW S hS z l r hO,hG,hWidth]
    change ENNReal.ofReal (M/(3*(W+2:ℝ)*V))*((d⁻¹*ENNReal.ofReal (Tᴴ*T).det.re)*B)=_
    rw [hMass,show V=_ from hV]
    exact (mul_assoc _ _ _).symm
  have hOverlap : (∑ p,conj (L p)*R p)=∑ j,l j*r j := by
    change (∑ p : PathPhaseSite W n,conj (conj (l (e.symm p)))*r (e.symm p))=_
    simp only [Complex.conj_conj]
    exact e.symm.sum_comp (fun j ↦ l j*r j)
  have hInv : Γ⁻¹=ENNReal.ofReal (pathPhaseAngleInverseMark W u t w) := by
    unfold Γ
    rw [jointProjectiveLineMark_inv_eq (W+2) hW S l r hM hO,hWidth]
    change ENNReal.ofReal (3*(W+2:ℝ)*‖∑ j,l j*r j‖^2/M)=_
    rw [hMass,← hOverlap,mul_div_assoc,pathPhaseOverlap_normalized_eq_blockAngles L R hu ht]
    unfold pathPhaseAngleInverseMark
    congr 1
    ring
  have hΓ₀ : Γ≠0 := (ENNReal.ofReal_pos.mpr (div_pos hM
    (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hO))))).ne'
  have hΓ₁ : Γ≠∞ := ENNReal.ofReal_ne_top
  have hI : 0≤pathPhaseAngleInverseMark W u t w := by unfold pathPhaseAngleInverseMark; positivity
  refine ⟨hMark,?_⟩
  calc
    _=(J*Γ)*(Γ⁻¹)^2 := by
      symm
      rw [pow_two]
      calc
        _=(J*(Γ*Γ⁻¹))*Γ⁻¹ := by ac_rfl
        _=_ := by rw [ENNReal.mul_inv_cancel hΓ₀ hΓ₁,mul_one]
    _=_ := by rw [hMark,hInv,← ENNReal.ofReal_pow hI,mul_assoc]

end NHBandPoisson
