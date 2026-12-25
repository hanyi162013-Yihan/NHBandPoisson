module

public import NHBandPoisson.PhasePolynomialDilation
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.MeasureTheory.Function.L2Space

/-! The polynomial coordinate space inside (L^2) of a tilted phase. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace NHBandPoisson

noncomputable def phasePolynomialFun {D : ℕ} (p : Fin (D+1) → ℂ) (x : ℝ) : ℂ :=
  vectorPolynomialEval p (phaseAtAngle x)

theorem memLp_phasePolynomialFun (a : ℝ) {D : ℕ} (p : Fin (D+1) → ℂ) :
    MemLp (phasePolynomialFun p) 2 (phaseAngleLaw a) := by
  haveI := isProbabilityMeasure_phaseAngleLaw a
  have hCont : Continuous (phasePolynomialFun p) :=
    (continuous_vectorPolynomialEval p).comp continuous_phaseAtAngle
  apply MemLp.of_bound hCont.aestronglyMeasurable (∑ i, ‖p i‖)
  apply ae_of_all
  intro x
  unfold phasePolynomialFun vectorPolynomialEval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  simp [norm_smul,norm_pow]

noncomputable def phasePolynomialToLp (D : ℕ) (a : ℝ) :
    (Fin (D+1) → ℂ) →ₗ[ℂ] Lp ℂ 2 (phaseAngleLaw a) where
  toFun p := (memLp_phasePolynomialFun a p).toLp (phasePolynomialFun p)
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(memLp_phasePolynomialFun a (p+q)).coeFn_toLp,
      (memLp_phasePolynomialFun a p).coeFn_toLp,(memLp_phasePolynomialFun a q).coeFn_toLp,
      Lp.coeFn_add ((memLp_phasePolynomialFun a p).toLp _) ((memLp_phasePolynomialFun a q).toLp _)]
      with x hpq hp hq hAdd
    rw [hpq,hAdd,Pi.add_apply,hp,hq]
    simp only [phasePolynomialFun,vectorPolynomialEval,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(memLp_phasePolynomialFun a (c • p)).coeFn_toLp,
      (memLp_phasePolynomialFun a p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_phasePolynomialFun a p).toLp _)] with x hcp hp hs
    simp only [RingHom.id_apply]
    rw [hcp,hs,Pi.smul_apply,hp]
    simp only [phasePolynomialFun,vectorPolynomialEval,Pi.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ smul_comm _ _ _)

theorem phasePolynomialToLp_ae (D : ℕ) (a : ℝ) (p : Fin (D+1) → ℂ) :
    ⇑(phasePolynomialToLp D a p) =ᵐ[phaseAngleLaw a] phasePolynomialFun p :=
  (memLp_phasePolynomialFun a p).coeFn_toLp

theorem sq_norm_L2_eq_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖^2=∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def]
  change Complex.reCLM (∫ x, ⟪f x,f x⟫_ℂ ∂μ)=_
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem sq_norm_phasePolynomialToLp (D : ℕ) (a : ℝ) (p : Fin (D+1) → ℂ) :
    ‖phasePolynomialToLp D a p‖^2=∫ x, ‖phasePolynomialFun p x‖^2 ∂phaseAngleLaw a := by
  rw [sq_norm_L2_eq_integral_norm_sq]
  exact integral_congr_ae ((phasePolynomialToLp_ae D a p).mono (fun x h ↦ by
    change ‖phasePolynomialToLp D a p x‖^2=‖phasePolynomialFun p x‖^2
    rw [h]))

open scoped Polynomial in
theorem phasePolynomialToLp_injective {a : ℝ} (ha : 0≤a) (D : ℕ) :
    Function.Injective (phasePolynomialToLp D a) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hZ
  let P : ℂ[X] := Polynomial.ofFn (D+1) p
  have hEval (z : ℂ) : P.eval z=vectorPolynomialEval p z := by
    change (Polynomial.ofFn (D+1) p).eval z=_
    simp only [Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finsetSum,
      Polynomial.eval_monomial,vectorPolynomialEval,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  have hZero (z : ℂ) (hz : ‖z‖≤2) : P.IsRoot z := by
    have h := sq_norm_vectorPolynomialEval_le_phaseAngleLaw p ha z hz
    change ‖vectorPolynomialEval p z‖^2≤_*(∫ x, ‖phasePolynomialFun p x‖^2 ∂phaseAngleLaw a) at h
    rw [← sq_norm_phasePolynomialToLp,hZ,norm_zero,zero_pow (by decide : 2≠0),mul_zero] at h
    change P.eval z=0
    rw [hEval]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (vectorPolynomialEval p z)])
  have hInterval : (Ioo (-1) 1 : Set ℝ).Infinite := Set.Ioo_infinite (by norm_num)
  have hP : P=0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((hInterval.image Complex.ofReal_injective.injOn).mono (by
      rintro _ ⟨x,hx,rfl⟩
      exact hZero _ (by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)))
  apply Polynomial.injective_ofFn (D+1)
  rw [← show P=Polynomial.ofFn (D+1) p from rfl,hP,map_zero]

end NHBandPoisson
