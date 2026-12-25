module

public import NHBandPoisson.CriticalRingCircleMassLaw
public import Mathlib.Analysis.Fourier.AddCircle

/-! Translation acts on each centered mass Fourier coordinate by
its character. Stationarity forces all products of nonzero total
frequency to have zero expectation. -/

@[expose] public noncomputable section

open AddCircle MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def circleMassFourierCoordinate (n : ℤ) (f : C(UnitAddCircle, ℝ)) : ℂ :=
  fourierCoeff (fun u : UnitAddCircle ↦ ((f u-1:ℝ):ℂ)) n

private theorem fourier_argument_add (n : ℤ) (u v : UnitAddCircle) :
    fourier n (u+v) = fourier n u*fourier n v := by
  simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]

private theorem prod_fourier_char {I : Type*} (s : Finset I) (n : I → ℤ)
    (u : UnitAddCircle) :
    (∏ i ∈ s, fourier (n i) u) = fourier (∑ i ∈ s, n i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_add]

private theorem exists_fourier_eq_neg_one {n : ℤ} (hn : n ≠ 0) :
    ∃ t : UnitAddCircle, fourier n t = -1 := by
  refine ⟨(((1:ℝ)/2/(n:ℝ)):UnitAddCircle),?_⟩
  simpa only [zero_add,fourier_eval_zero] using fourier_add_half_inv_index hn
    zero_lt_one (0:UnitAddCircle)

theorem circleMassFourierCoordinate_translate (n : ℤ) (a : UnitAddCircle) (f : C(UnitAddCircle, ℝ)) :
    circleMassFourierCoordinate n (circleMassTranslate a f) =
      fourier n a*circleMassFourierCoordinate n f := by
  let H (t : UnitAddCircle) := fourier (-n) t*((f t-1:ℝ):ℂ)
  have hInv : fourier n a*fourier (-n) a = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  change (∫ t : UnitAddCircle, fourier (-n) t * ((f (t+a)-1:ℝ):ℂ) ∂haarAddCircle) =
    fourier n a*(∫ t, H t ∂haarAddCircle)
  calc
    _ = ∫ t, fourier n a*H (t+a) ∂haarAddCircle := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      dsimp only [H]
      rw [fourier_argument_add]
      calc
        _ = 1*(fourier (-n) t*((f (t+a)-1:ℝ):ℂ)) := (one_mul _).symm
        _ = _ := by rw [← hInv]; ring
    _ = fourier n a*(∫ t, H (t+a) ∂haarAddCircle) := integral_const_mul _ _
    _ = _ := by rw [integral_add_right_eq_self H a]

theorem circleMassFourierCoordinate_neg (n : ℤ) (f : C(UnitAddCircle, ℝ)) :
    circleMassFourierCoordinate (-n) f = conj (circleMassFourierCoordinate n f) := by
  unfold circleMassFourierCoordinate fourierCoeff
  rw [← integral_conj,neg_neg]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [smul_eq_mul,map_mul,Complex.conj_ofReal,← fourier_neg,neg_neg]

theorem lipschitz_circleMassFourierCoordinate (n : ℤ) :
    LipschitzWith 1 (circleMassFourierCoordinate n) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let H (f : C(UnitAddCircle, ℝ)) (t : UnitAddCircle) := fourier (-n) t*((f t-1:ℝ):ℂ)
  have hH (f : C(UnitAddCircle, ℝ)) : Integrable (H f) haarAddCircle :=
    ((fourier (-n)).continuous.mul (Complex.continuous_ofReal.comp (f.continuous.sub
      continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  change ‖(∫ t, H f t ∂haarAddCircle)-(∫ t, H g t ∂haarAddCircle)‖ ≤ ‖f-g‖
  rw [← integral_sub (hH f) (hH g)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hBound (t : UnitAddCircle) : ‖H f t-H g t‖ ≤ ‖f-g‖ := by
    have he : H f t-H g t = fourier (-n) t*((f t-g t:ℝ):ℂ) := by
      unfold H
      push_cast
      ring
    rw [he,norm_mul,show ‖fourier (-n) t‖ = 1 from Circle.norm_coe _,one_mul,Complex.norm_real]
    exact ContinuousMap.norm_coe_le_norm (f-g) t
  exact (integral_mono ((hH f).sub (hH g)).norm (integrable_const _) hBound).trans_eq (by simp)

theorem continuous_circleMassFourierCoordinate (n : ℤ) : Continuous (circleMassFourierCoordinate n) :=
  (lipschitz_circleMassFourierCoordinate n).continuous

theorem circleMassFourierCoordinate_one (n : ℤ) : circleMassFourierCoordinate n 1 = 0 := by
  unfold circleMassFourierCoordinate fourierCoeff
  simp

theorem norm_circleMassFourierCoordinate_le (n : ℤ) (f : C(UnitAddCircle, ℝ)) :
    ‖circleMassFourierCoordinate n f‖ ≤ ‖f‖+1 := by
  have h := (lipschitz_circleMassFourierCoordinate n).dist_le_mul f 1
  rw [NNReal.coe_one,one_mul,circleMassFourierCoordinate_one,dist_zero_right,dist_eq_norm] at h
  exact h.trans ((norm_sub_le _ _).trans_eq (by rw [norm_one]))

theorem integrable_circleMassFourierProduct
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    {I : Type*} (s : Finset I) (n : I → ℤ)
    (hN : Integrable (fun f ↦ ‖f‖^s.card) (R : Measure C(UnitAddCircle, ℝ))) :
    Integrable (fun f ↦ ∏ i ∈ s, circleMassFourierCoordinate (n i) f)
      (R : Measure C(UnitAddCircle, ℝ)) := by
  let G (f : C(UnitAddCircle, ℝ)) := ∏ i ∈ s, circleMassFourierCoordinate (n i) f
  have hG : Continuous G := continuous_finsetProd _ fun i _ ↦ continuous_circleMassFourierCoordinate (n i)
  refine ((hN.add (integrable_const 1)).const_mul ((2:ℝ)^s.card)).mono'
    hG.aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
  change ‖G f‖ ≤ 2^s.card*(‖f‖^s.card+1)
  have hB : ‖G f‖ ≤ (‖f‖+1)^s.card := by
    unfold G
    rw [norm_prod,← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_circleMassFourierCoordinate_le (n i) f)
  have hM : ‖f‖+1 ≤ 2*max ‖f‖ 1 := by
    linarith only [le_max_left ‖f‖ (1:ℝ),le_max_right ‖f‖ (1:ℝ)]
  refine hB.trans ((pow_le_pow_left₀ (by positivity) hM s.card).trans ?_)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖f‖ (1:ℝ) with h | h
  · rw [max_eq_right h,one_pow]
    exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right zero_le_one

theorem integral_circleMassFourierProduct_eq_zero_of_nonzero_sum
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hStat : ∀ a : UnitAddCircle, R.map (circleMassTranslate a) = R)
    {I : Type*} (s : Finset I) (n : I → ℤ) (hn : (∑ i ∈ s, n i) ≠ 0) :
    (∫ f, ∏ i ∈ s, circleMassFourierCoordinate (n i) f ∂(R : Measure C(UnitAddCircle, ℝ))) = 0 := by
  let μ := (R : Measure C(UnitAddCircle, ℝ))
  let G (f : C(UnitAddCircle, ℝ)) := ∏ i ∈ s, circleMassFourierCoordinate (n i) f
  have hG : Continuous G := continuous_finsetProd _ fun i _ ↦ continuous_circleMassFourierCoordinate (n i)
  obtain ⟨a,ha⟩ := exists_fourier_eq_neg_one hn
  let T := circleMassTranslate a
  have hT : Measurable T := (continuous_circleMassTranslate a).measurable
  have hMap : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure (hStat a)
  have hRotate (f : C(UnitAddCircle, ℝ)) : G (T f) = -G f := by
    simp only [G,T,circleMassFourierCoordinate_translate,Finset.prod_mul_distrib,prod_fourier_char,
      ha,neg_one_mul]
  have h := integral_map hT.aemeasurable hG.aestronglyMeasurable (μ := μ)
  rw [hMap] at h
  simp only [hRotate,integral_neg] at h
  change (∫ f, G f ∂μ) = 0
  linear_combination (1/2:ℂ)*h

theorem integral_circleMassFourierCoordinate_mul_conj_eq_zero
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hStat : ∀ a : UnitAddCircle, R.map (circleMassTranslate a) = R)
    {n m : ℤ} (h : n ≠ m) :
    (∫ f, circleMassFourierCoordinate n f*conj (circleMassFourierCoordinate m f)
      ∂(R : Measure C(UnitAddCircle, ℝ))) = 0 := by
  let j (b : Bool) := if b then -m else n
  have hBool : (Finset.univ : Finset Bool) = {false,true} := by decide
  have hj : (∑ b ∈ (Finset.univ : Finset Bool), j b) ≠ 0 := by
    simpa [hBool,j,sub_eq_add_neg] using sub_ne_zero.mpr h
  have he := integral_circleMassFourierProduct_eq_zero_of_nonzero_sum R hStat Finset.univ j hj
  simpa [hBool,j,circleMassFourierCoordinate_neg,mul_comm] using he

end NHBandPoisson
