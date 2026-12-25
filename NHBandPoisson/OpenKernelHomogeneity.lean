module

public import NHBandPoisson.OpenKernelRegressionScale
public import NHBandPoisson.GaussianRowMark

/-! Homogeneity of the actual Gaussian action density and the full kernel
regression under rescaling a projective representative. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem openKernelInput_smul (c : ℂ) (v : BandVector W ℓ) (b : Fin ℓ) :
    openKernelInput (c • v) b = c • openKernelInput v b := by
  funext j
  by_cases h : OpenAdjacent b j.1 <;> simp [openKernelInput,h]

theorem openKernelFullResidual_smul_input {c : ℂ} (hc : c ≠ 0) (v : BandVector W ℓ)
    (A : BandMatrix W ℓ) :
    openKernelFullResidual (c • v) A = openKernelFullResidual v A := by
  funext r
  change gaussianRowResidual (openKernelInput (c • v) r.1) (A r) =
    gaussianRowResidual (openKernelInput v r.1) (A r)
  let a := openKernelInput v r.1
  rw [openKernelInput_smul]
  change gaussianRowResidual (c • a) (A r) = gaussianRowResidual a (A r)
  rw [gaussianRowResidual, gaussianRowAction_coeff_smul, gaussianRowLift_coeff_smul a _ hc]
  rfl

theorem circularGaussianDensity_smul_action {I : Type*} [Fintype I]
    {σ : ℝ≥0} (hσ : 0 < σ) (a : I → ℂ) (ha : ∃ j, a j ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (u : ℂ) :
    circularGaussianDensity (gaussianRowActionVariance σ (c • a)) (c*u) =
      ENNReal.ofReal ((‖c‖^2)⁻¹) * circularGaussianDensity (gaussianRowActionVariance σ a) u := by
  obtain ⟨j,hj⟩ := ha
  have h : ∃ k, (c • a) k ≠ 0 := ⟨j,mul_ne_zero hc hj⟩
  have he : (fun k ↦ (c • a) k / c) = a := by
    funext k
    change c * a k / c = a k
    field_simp
  rw [← circularGaussianDensity_normalized_row hσ (c • a) h hc u, he]

theorem openKernelRawActionDensity_smul (hW : 0 < W) (z : ℂ) (i : Site W ℓ)
    {c : ℂ} (hc : c ≠ 0) (v : BandVector W ℓ)
    (hv : ∀ r : DeletedSite i, ∃ j : OpenKernelActive r.val, v j.val ≠ 0) :
    openKernelRawActionDensity z i (c • v) =
      ENNReal.ofReal ((‖c‖^2)⁻¹ ^ Fintype.card (DeletedSite i)) * openKernelRawActionDensity z i v := by
  let σ : ℝ≥0 := (6 * (W : ℝ≥0))⁻¹
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  let d (r : DeletedSite i) :=
    circularGaussianDensity (gaussianRowActionVariance σ (fun j : OpenKernelActive r.val ↦ v j.val))
      (z*v r.val)
  have hr (r : DeletedSite i) :
      circularGaussianDensity
        (gaussianRowActionVariance σ (fun j : OpenKernelActive r.val ↦ (c • v) j.val))
        (z*(c • v) r.val) = ENNReal.ofReal ((‖c‖^2)⁻¹) * d r := by
    have hcz : z*(c • v) r.val = c*(z*v r.val) := by
      change z*(c*v r.val) = _
      ring
    rw [hcz]
    exact circularGaussianDensity_smul_action hσ _ (hv r) hc _
  unfold openKernelRawActionDensity
  calc
    _ = ∏ r : DeletedSite i, ENNReal.ofReal ((‖c‖^2)⁻¹) * d r :=
      Finset.prod_congr rfl fun r _ ↦ hr r
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (sq_nonneg ‖c‖))]

theorem measurable_circularGaussianDensity_joint :
    Measurable (fun p : ℝ≥0 × ℂ ↦ circularGaussianDensity p.1 p.2) := by
  unfold circularGaussianDensity
  exact (measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
    (measurable_fst.prodMk (Complex.continuous_re.measurable.comp measurable_snd)))).mul
    (measurable_uncurry_gaussianPDF.comp (measurable_const.prodMk
      (measurable_fst.prodMk (Complex.continuous_im.measurable.comp measurable_snd))))

theorem measurable_openKernelRawActionDensity (z : ℂ) (i : Site W ℓ) :
    Measurable (openKernelRawActionDensity z i) := by
  unfold openKernelRawActionDensity
  apply Finset.measurable_fun_prod
  intro r _
  let a (v : BandVector W ℓ) (j : OpenKernelActive r.val) := v j.val
  have ha : Measurable a := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hu : Measurable (fun v : BandVector W ℓ ↦ z*v r.val) :=
    measurable_const.mul (measurable_pi_apply r.val)
  change Measurable ((fun p : ℝ≥0 × ℂ ↦ circularGaussianDensity p.1 p.2) ∘
    (fun v : BandVector W ℓ ↦ (gaussianRowActionVariance ((6 * (W : ℝ≥0))⁻¹) (a v),z*v r.val)))
  exact measurable_circularGaussianDensity_joint.comp
    (((continuous_gaussianRowActionVariance _).measurable.comp ha).prodMk hu)

end NHBandPoisson
