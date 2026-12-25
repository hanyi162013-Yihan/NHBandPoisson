module

public import NHBandPoisson.BandPairAffineFibre
public import NHBandPoisson.BandPairGaussianDensityTranslation
public import NHBandPoisson.RowMarkedJacobianNumerator
public import NHBandPoisson.GaussianHolomorphicSumCenter

/-! After the common translation the marked fibre's integrand is a
finite sum of Gaussian-weighted squared holomorphic functions. -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {Spt : BandPairSupport ℓ}

noncomputable def bandPairFibreJacobian (i : Site W ℓ) (A : BandMatrix W ℓ)
    (z : ℂ) (v : BandVector W ℓ) : BandMatrix W ℓ :=
  (A-z • 1)*pinnedTangentMatrix i-Matrix.vecMulVec v (Pi.single i 1)

theorem bandPairFibreJacobian_pinnedVector (i : Site W ℓ) (A : BandMatrix W ℓ) (x : BandVector W ℓ) :
    bandPairFibreJacobian i A (x i) (pinnedVector i x)=pinnedResidualJacobianMatrix A i x :=
  rfl

noncomputable def bandPairFibreWeight (q : BandPairPivots Spt W) (i a : Site W ℓ)
    (v w : BandVector W ℓ) (z g : ℂ) (b : BandPairFreeRows q) : ℝ≥0∞ :=
  let A := bandPairChartMatrix q v w z (z+g) b
  let D := ‖∏ r, bandPairChartDet q v w r‖^2
  ENNReal.ofReal (rowMarkedJacobianNumerator Spt.adjacent (A-z • 1) a*
    ‖(bandPairFibreJacobian i A (z+g) w).det‖^2/D)*
      bandPairActiveGaussianDensity Spt A

theorem differentiable_det_bandPairFibreJacobian_affine (i : Site W ℓ) (A P : BandMatrix W ℓ)
    (z : ℂ) (v : BandVector W ℓ) (hv : v i=1) :
    Differentiable ℂ (fun ζ : ℂ ↦ (bandPairFibreJacobian i (A+ζ • P) (z+ζ) v).det) := by
  have hV : pinnedVector i v=v := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [pinnedVector_at_pin,hv]
    · simp only [pinnedVector,ite_eq_right hj]
  have hU (ζ : ℂ) : pinnedVector i (Function.update v i ζ)=v := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [pinnedVector_at_pin,hv]
    · simp only [pinnedVector,ite_eq_right hj,Function.update_of_ne hj]
  have hEq (ζ : ℂ) : bandPairFibreJacobian i (A+ζ • P) (z+ζ) v=
      pinnedResidualJacobianMatrix (A-z • 1+ζ • P) i (Function.update v i ζ) := by
    simp only [bandPairFibreJacobian,pinnedResidualJacobianMatrix,Function.update_self,hU,add_smul]
    congr 2
    abel
  simp_rw [hEq]
  exact differentiable_det_pinnedResidualJacobian_of_affine i v (A-z • 1) P

set_option maxHeartbeats 1900000 in
theorem bandPairFibreWeight_exists_holomorphic_translation (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (hw : w i=1) (z g : ℂ) (b : BandPairFreeRows q)
    (P : BandMatrix W ℓ) (hP : ∀ i j, ¬Spt.adjacent i.1 j.1 → P i j=0)
    (hPv : P *ᵥ v=v) (hPw : P *ᵥ w=w)
    : ∃ (α : ℝ≥0∞) (f : BandPairActive Spt a → ℂ → ℂ),
      (∀ j, Differentiable ℂ (f j)) ∧
      ∀ ζ, bandPairFibreWeight q i a v w (z+ζ) g (b+ζ • bandPairChartFreeRows q P)=
        α*(∑ j,ENNReal.ofReal (gaussianHolomorphicWeight (3*(W:ℝ)*gaussianBandFrobeniusSq P) (f j) ζ)) := by
  let A := bandPairChartMatrix q v w z (z+g) b
  let D := ‖∏ r, bandPairChartDet q v w r‖^2
  let C := 3*(W:ℝ)*gaussianBandFrobeniusSq P
  let α := ENNReal.ofReal ((3*(W:ℝ)*D)⁻¹)*bandPairActiveGaussianDensity Spt A
  let M (ζ : ℂ) := A-z • 1+ζ • (P-1)
  let J (ζ : ℂ) := (bandPairFibreJacobian i (A+ζ • P) (z+g+ζ) w).det
  let G (ζ : ℂ) := Complex.exp (-(3*(W:ℂ))*gaussianBandPairing P A*ζ)
  let f (j : BandPairActive Spt a) (ζ : ℂ) := (M ζ).adjugate j.val a * J ζ * G ζ
  have hEntire (j : BandPairActive Spt a) : Differentiable ℂ (f j) :=
    ((differentiable_adjugate_entry_affine (A-z • 1) (P-1) j.val a).mul
      (differentiable_det_bandPairFibreJacobian_affine i A P (z+g) w hw)).mul (by unfold G; fun_prop)
  have hA (r c : Site W ℓ) (hN : ¬Spt.adjacent r.1 c.1) : A r c=0 :=
    bandPairChartMatrix_supported q v w z (z+g) b r c hN
  have hEq (ζ : ℂ) :
      bandPairFibreWeight q i a v w (z+ζ) g (b+ζ • bandPairChartFreeRows q P)=
        α*(∑ j, ENNReal.ofReal (gaussianHolomorphicWeight C (f j) ζ)) := by
    have hAζ : bandPairChartMatrix q v w (z+ζ) (z+ζ+g) (b+ζ • bandPairChartFreeRows q P)=A+ζ • P := by
      rw [show z+ζ+g=(z+g)+ζ by ring]
      exact bandPairChartMatrix_translate q h z (z+g) ζ b hP hPv hPw
    have hM : A+ζ • P-(z+ζ) • (1:BandMatrix W ℓ)=M ζ := by
      unfold M
      rw [add_smul,smul_sub]
      abel
    unfold bandPairFibreWeight
    dsimp only
    rw [hAζ,hM,show z+ζ+g=(z+g)+ζ by ring,bandPairActiveGaussianDensity_translate Spt hW A P ζ hA hP]
    change ENNReal.ofReal (rowMarkedJacobianNumerator Spt.adjacent (M ζ) a*‖J ζ‖^2/D)*
      (bandPairActiveGaussianDensity Spt A*ENNReal.ofReal (Real.exp (-C*‖ζ‖^2)*‖G ζ‖^2))=_
    have hSum : (∑ j : BandPairActive Spt a, gaussianHolomorphicWeight C (f j) ζ)=
        (∑ j : BandPairActive Spt a, ‖(M ζ).adjugate j.val a‖^2)*
          (‖J ζ‖^2*(Real.exp (-C*‖ζ‖^2)*‖G ζ‖^2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [gaussianHolomorphicWeight,f,norm_mul,mul_pow]
      ring
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ gaussianHolomorphicWeight_nonneg _ _ _),hSum]
    unfold α rowMarkedJacobianNumerator
    calc
      _ = bandPairActiveGaussianDensity Spt A*(ENNReal.ofReal
          ((∑ j : BandPairActive Spt a, ‖(M ζ).adjugate j.val a‖^2)/(3*(W:ℝ))*‖J ζ‖^2/D)*
          ENNReal.ofReal (Real.exp (-C*‖ζ‖^2)*‖G ζ‖^2)) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        rw [show ENNReal.ofReal ((3*(W:ℝ)*D)⁻¹)*bandPairActiveGaussianDensity Spt A =
          bandPairActiveGaussianDensity Spt A*ENNReal.ofReal ((3*(W:ℝ)*D)⁻¹) by ac_rfl,mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
  exact ⟨α,f,hEntire,hEq⟩

set_option maxHeartbeats 1900000 in
theorem bandPairFibreWeight_zero_le_translatedDisk (hW : 0<W)
    (q : BandPairPivots Spt W) (i a : Site W ℓ) (v w : BandVector W ℓ)
    (h : (v,w)∈bandPairChartDomain q) (hw : w i=1) (z g : ℂ) (b : BandPairFreeRows q)
    (P : BandMatrix W ℓ) (hP : ∀ i j, ¬Spt.adjacent i.1 j.1 → P i j=0)
    (hPv : P *ᵥ v=v) (hPw : P *ᵥ w=w)
    {R : ℝ} (hR : 0<R) (hScale : (3*(W:ℝ)*gaussianBandFrobeniusSq P)*R^2≤24) :
    bandPairFibreWeight q i a v w z g b≤
      ENNReal.ofReal (gaussianHolomorphicDiskScale R)*
        ∫⁻ ζ in ball (0:ℂ) R, bandPairFibreWeight q i a v w (z+ζ) g (b+ζ • bandPairChartFreeRows q P) := by
  obtain ⟨α,f,hEntire,hEq⟩ :=
    bandPairFibreWeight_exists_holomorphic_translation hW q i a v w h hw z g b P hP hPv hPw
  have hC : 0≤3*(W:ℝ)*gaussianBandFrobeniusSq P := by unfold gaussianBandFrobeniusSq; positivity
  have h0 := hEq 0
  simp only [add_zero,zero_smul] at h0
  rw [h0]
  simp_rw [hEq]
  exact weighted_gaussianHolomorphicSum_zero_le_diskIntegral f hEntire α hC hR hScale

end NHBandPoisson
