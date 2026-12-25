module

public import NHBandPoisson.OpenCofactorReferenceMixture

/-! The normalized cofactor expectation differs from the original
one by the deterministic column scales. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

theorem norm_openCofactor_mul_amplitudeBasis_sq (R : BandMatrix W (n+1))
    (a : Fin W) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 ≤ μ b) (d : Site W (n+1)) :
    ‖(R * openPathAmplitudeBasis a μ).adjugate (Fin.last n,a) d‖^2 =
      ‖R.adjugate (Fin.last n,a) d‖^2 * ∏ e : Fin n, μ e.castSucc := by
  let i : Site W (n+1) := (Fin.last n,a)
  let T := openPathAmplitudeBasis a μ
  let p : BandVector W (n+1) := Pi.single i 1
  have hp : p ᵥ* T = p := by
    unfold p
    rw [Matrix.single_vecMul]
    simp only [one_smul]
    exact openPathAmplitudeBasis_anchorRow a μ
  change ‖(R*T).adjugate i d‖^2 = ‖R.adjugate i d‖^2 * _
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply]
  have h : R.updateRow d p * T = (R*T).updateRow d p := by
    rw [Matrix.updateRow_mul,hp]
  rw [← h]
  exact norm_det_mul_openPathAmplitudeBasis_sq (R.updateRow d p) a μ hμ

/-- The determinant cost of standardizing every free column to variance
one, with the terminal anchor column kept fixed. -/
theorem norm_openCofactor_mul_standardize_sq (R : BandMatrix W (n+1))
    (a : Fin W) (d : Site W (n+1)) (s : ℝ) (hs : 0 ≤ s) :
    let i : Site W (n+1) := (Fin.last n,a)
    let T : BandMatrix W (n+1) := Matrix.diagonal (fun j ↦ if j=i then 1 else (Real.sqrt s : ℂ))
    ‖(R*T).adjugate i d‖^2 =
      ‖R.adjugate i d‖^2 * s^Fintype.card (DeletedSite i) := by
  let i : Site W (n+1) := (Fin.last n,a)
  let T : BandMatrix W (n+1) := Matrix.diagonal (fun j ↦ if j=i then 1 else (Real.sqrt s : ℂ))
  let p : BandVector W (n+1) := Pi.single i 1
  have hp : p ᵥ* T = p := by
    unfold p
    rw [Matrix.single_vecMul,one_smul]
    funext b
    by_cases hb : b=i
    · subst b
      simp [T]
    · simp [T,Ne.symm hb]
  have h : R.updateRow d p * T = (R*T).updateRow d p := by
    rw [Matrix.updateRow_mul,hp]
  change ‖(R*T).adjugate i d‖^2 = ‖R.adjugate i d‖^2 * _
  rw [Matrix.adjugate_apply,Matrix.adjugate_apply,← h,Matrix.det_mul,norm_mul,mul_pow]
  congr 1
  have hProd : (∏ b : Site W (n+1), if b=i then 1 else (Real.sqrt s : ℂ)) =
      (Real.sqrt s : ℂ)^Fintype.card (DeletedSite i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hEr : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by ext b; simp
    simp only [ite_true,mul_one]
    rw [hEr]
    have he := Finset.prod_subtype_eq_prod_filter (s := Finset.univ) (p := (· ≠ i))
      (fun b ↦ if b=i then 1 else (Real.sqrt s : ℂ))
    rw [← he,Finset.subtype_univ]
    have hEach (b : DeletedSite i) : (if b.val=i then 1 else (Real.sqrt s : ℂ)) = (Real.sqrt s : ℂ) :=
      ite_eq_right b.property
    simp_rw [hEach,Finset.prod_const,Finset.card_univ]
  unfold T
  rw [Matrix.det_diagonal,hProd,norm_pow,← pow_mul,mul_comm _ 2,pow_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs]

theorem openRightCofactorSquaredMean_mul_normalization (a : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (d : Site W (n+1)) :
    let S := (3*W:ℝ)^Fintype.card (DeletedSite ((Fin.last n,a) : Site W (n+1)))
    let P := ∏ e : Fin n, μ e.castSucc
    ENNReal.ofReal (P*S)*openRightCofactorSquaredMean z (alignedVector a μ) (Fin.last n,a) d =
      ENNReal.ofReal (determinantMoment (openArbitraryRetainedMoments a d z μ)).re := by
  intro S P
  let v := alignedVector a μ
  let Y (A : BandMatrix W (n+1)) := openKernelFullResidual v (shiftedBandMatrix A z)
  let Z (A : BandMatrix W (n+1)) := Y A*openPathAmplitudeBasis a μ*openKernelStandardize a
  have hS : 0≤S := by unfold S; positivity
  have hP : 0≤P := Finset.prod_nonneg fun e _ ↦ (hμ e.castSucc).le
  have hEq (A : BandMatrix W (n+1)) :
      ‖(Z A).adjugate (Fin.last n,a) d‖^2=(P*S)*‖(Y A).adjugate (Fin.last n,a) d‖^2 := by
    unfold Z
    rw [openKernelStandardize,norm_openCofactor_mul_standardize_sq _ a d (3*W) (by positivity),
      norm_openCofactor_mul_amplitudeBasis_sq _ a μ (fun b ↦ (hμ b).le)]
    change _*P*S=(P*S)*_
    ring
  have hMeas : Measurable (fun A : BandMatrix W (n+1) ↦
      ENNReal.ofReal (‖(Y A).adjugate (Fin.last n,a) d‖^2)) := ENNReal.measurable_ofReal.comp
    ((((continuous_adjugate_apply (Fin.last n,a) d).comp
      ((continuous_openKernelFullResidual v).comp (continuous_shiftedBandMatrix z))).norm).pow 2).measurable
  rw [← lintegral_openArbitraryNormalizedCofactor_eq_determinantMoment a d z μ hμ]
  unfold openRightCofactorSquaredMean
  rw [← lintegral_const_mul _ hMeas]
  apply lintegral_congr
  intro A
  rw [hEq A,ENNReal.ofReal_mul (mul_nonneg hP hS)]

end NHBandPoisson
