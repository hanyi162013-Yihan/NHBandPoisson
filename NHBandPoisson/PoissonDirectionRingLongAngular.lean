module

public import NHBandPoisson.PoissonDirectionRingCounting
public import NHBandPoisson.KernelThetaExponentialMoments
public import NHBandPoisson.UnitaryAnchorSamplerInvariance

/-! A single cofactor mark biases one left coordinate by its squared
modulus. Even after this weighting, a right coordinate has bounded
exponential moments below the critical tilt. The two vectors may be
arbitrarily correlated. Only their individual Haar laws are used. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

variable {W n m : ℕ}

abbrev Rotation (W n : ℕ) := Fin n → ComplexUnitary (Fin W)

def rotateVector (U : Rotation W n) (v : BandVector W n) :=
  diagonalBlockMatrix (fun b ↦ (U b).val) *ᵥ v

def angularShare (i : Site W n) (v : BandVector W n) (U : Rotation W n) :=
  eigenlineCoordinateShares (unitaryBlockMark U (0,lineProjector v)).2 i.1 i.2

theorem angularShare_eq (i : Site W n) (v : BandVector W n) (U : Rotation W n) :
    angularShare i v U = ‖rotateVector U v i‖^2 / blockMass v i.1 := by
  let D := diagonalBlockMatrix (fun b ↦ (U b).val)
  change ((D * lineProjector v * Dᴴ) i i).re / markedBlockMass (D * lineProjector v * Dᴴ) i.1 = _
  rw [← lineProjector_mulVec,lineProjector_apply_diag,markedBlockMass_lineProjector]
  unfold D
  rw [blockMass_diagonalBlockMatrix_mulVec _ (fun j ↦ complexUnitary_conjTranspose_mul (U j))]
  rfl

theorem measurable_angularShare (i : Site W n) (v : BandVector W n) :
    Measurable (angularShare i v) := by
  have he : Measurable (fun U : Rotation W n ↦ unitaryBlockMark U (0,lineProjector v)) :=
    measurable_unitaryBlockMark.comp (measurable_const.prodMk measurable_id)
  exact (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp
    (measurable_eigenlineCoordinateShares.comp he.snd))

theorem angularShare_nonneg (i : Site W n) (v : BandVector W n) (U : Rotation W n) :
    0 ≤ angularShare i v U := by
  rw [angularShare_eq]
  unfold blockMass
  positivity

theorem angularShare_map (i : Site (m+1) n) {v : BandVector (m+1) n}
    (hv : ∀ j, 0 < blockMass v j) :
    (blockUnitaryHaar (m+1) n).map (angularShare i v) = kernelThetaLaw m := by
  let F (U : Rotation (m+1) n) := eigenlineCoordinateShares (unitaryBlockMark U (0,lineProjector v)).2
  have hm : Measurable F := measurable_eigenlineCoordinateShares.comp
    (measurable_snd.comp (measurable_unitaryBlockMark.comp (measurable_const.prodMk measurable_id)))
  let e (s : Fin n → Fin (m+1) → ℝ) := s i.1 i.2
  have he : Measurable e := (measurable_pi_apply _).comp (measurable_pi_apply _)
  change Measure.map (e ∘ F) _ = _
  rw [← Measure.map_map he hm,show Measure.map F _ = _ from
    map_blockUnitaryHaar_eigenlineCoordinateShares (by omega) 0 v hv]
  exact share_map i

theorem angularShare_total (i : Site (m+1) n) {v : BandVector (m+1) n}
    (hv : ∀ j, 0 < blockMass v j) :
    (∫⁻ U, ENNReal.ofReal (((m+1:ℕ):ℝ)*angularShare i v U) ∂blockUnitaryHaar (m+1) n) = 1 := by
  let w := ((m+1:ℕ):ℝ)
  have hw : 0 < w := by unfold w; positivity
  let f (x : ℝ) := w*x
  have hi : Integrable f (kernelThetaLaw m) := integrable_kernelTheta_boundedContinuous _ (by unfold f; fun_prop)
  have hp : ∀ᵐ x ∂kernelThetaLaw m, 0 ≤ f x :=
    (ae_kernelThetaLaw_bounds m).mono fun x hx ↦ mul_nonneg hw.le hx.1
  have he : (∫ x,f x ∂kernelThetaLaw m) = 1 := by
    unfold f
    rw [integral_const_mul,integral_kernelTheta_identity]
    exact mul_one_div_cancel hw.ne'
  have hm : Measurable (fun x ↦ ENNReal.ofReal (f x)) := by unfold f; fun_prop
  have h := ofReal_integral_eq_lintegral_ofReal hi hp
  rw [he,ENNReal.ofReal_one,← angularShare_map i hv,lintegral_map hm (measurable_angularShare i v)] at h
  exact h.symm

theorem angularShare_moment (i : Site (m+2) n) {v : BandVector (m+2) n}
    (hv : ∀ j, 0 < blockMass v j) {b c : ℝ} (hc : 0 < c)
    (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) :
    let w := ((m+2:ℕ):ℝ)
    (∫⁻ U, ENNReal.ofReal (w*angularShare i v U * Real.exp (b*w*angularShare i v U))
      ∂blockUnitaryHaar (m+2) n) ≤ ENNReal.ofReal (1/c^2) := by
  intro w
  have h := lintegral_kernelTheta_scaled_pow_exp_le m 1 hc hGap
  simp only [pow_one,Nat.factorial_one,Nat.cast_one] at h
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (w*x*Real.exp (b*w*x))) := by fun_prop
  rw [← angularShare_map i hv,lintegral_map hm (measurable_angularShare i v)] at h
  exact h

/-- A bound for a left-weighted right share under one common block rotation. -/
theorem angularShare_pair (i : Site (m+2) n) {v u : BandVector (m+2) n}
    (hv : ∀ j, 0 < blockMass v j) (hu : ∀ j, 0 < blockMass u j) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hGap : c*((m+2:ℕ):ℝ) ≤ (m:ℝ)-b*((m+2:ℕ):ℝ)) :
    let w := ((m+2:ℕ):ℝ)
    (∫⁻ U, ENNReal.ofReal (w*angularShare i u U) *
      ENNReal.ofReal (Real.exp (b*w*angularShare i v U)) ∂blockUnitaryHaar (m+2) n) ≤
    ENNReal.ofReal (2/c^2) *
      ∫⁻ U, ENNReal.ofReal (w*angularShare i u U) ∂blockUnitaryHaar (m+2) n := by
  intro w
  let F (x : ℝ) := ENNReal.ofReal (w*x*Real.exp (b*w*x))
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hF : Measurable F := by unfold F; fun_prop
  have h (x y : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal (w*x) * ENNReal.ofReal (Real.exp (b*w*y)) ≤ F x + F y := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rcases le_total x y with hxy|hyx
    · exact le_add_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hw) (by positivity)))
    · apply le_add_right
      unfold F
      apply ENNReal.ofReal_le_ofReal
      gcongr
  have he := angularShare_total (m:=m+1) i hu
  dsimp only [w]
  rw [he,mul_one]
  refine (lintegral_mono fun U ↦ h (angularShare i u U) (angularShare i v U)
    (angularShare_nonneg _ _ _)).trans ?_
  rw [lintegral_add_left (show Measurable (fun U ↦ F (angularShare i u U)) from
    hF.comp (measurable_angularShare i u))]
  refine (add_le_add (angularShare_moment i hu hc hGap) (angularShare_moment i hv hc hGap)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson.DirectionRing
