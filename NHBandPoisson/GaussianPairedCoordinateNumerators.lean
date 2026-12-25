module

public import NHBandPoisson.GaussianDirectionProjectionLaw
public import NHBandPoisson.SpectralRotation

/-! One Gaussian coordinate and a projection using that coordinate
have a two-variable representation with the overlap as parameter. -/

@[expose] public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate NNReal

namespace NHBandPoisson

def circularGaussianPair (σ : ℝ≥0) : Measure (ℂ × ℂ) :=
  (circularGaussian σ).prod (circularGaussian σ)

instance (σ : ℝ≥0) : IsProbabilityMeasure (circularGaussianPair σ) := by
  unfold circularGaussianPair
  infer_instance

def gaussianPairProjection (c : ℂ) (d : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1, c * z.1 + (d : ℂ) * z.2)

theorem continuous_gaussianPairProjection (c : ℂ) (d : ℝ) : Continuous (gaussianPairProjection c d) :=
  continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

def gaussianPairSquaredProjection (c : ℂ) (d : ℝ) (z : ℂ × ℂ) : ℝ × ℝ :=
  (‖z.1‖ ^ 2, ‖(gaussianPairProjection c d z).2‖ ^ 2)

theorem continuous_gaussianPairSquaredProjection (c : ℂ) (d : ℝ) : Continuous (gaussianPairSquaredProjection c d) :=
  (continuous_fst.norm.pow 2).prodMk (((continuous_gaussianPairProjection c d).snd).norm.pow 2)

set_option maxHeartbeats 1800000 in
theorem map_circularGaussian_pi_zeroAndProjection (n : ℕ) (σ : ℝ≥0) (a : Fin (n + 2) → ℂ) :
    (Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)).map
      (fun z ↦ (z 0, ∑ j, conj (a j) * z j)) =
      (circularGaussianPair σ).map (gaussianPairProjection (conj (a 0))
        (Real.sqrt (directionLengthSq (a ∘ Fin.succ)))) := by
  let μ := Measure.pi (fun _ : Fin (n + 2) ↦ circularGaussian σ)
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ)
  let E (z : Fin (n + 2) → ℂ) := (z 0, z ∘ Fin.succ)
  let R (z : Fin (n + 1) → ℂ) := ∑ j, conj (a j.succ) * z j
  let S (z : ℂ) := (Real.sqrt (directionLengthSq (a ∘ Fin.succ)) : ℂ) * z
  let T (p : ℂ × ℂ) := (p.1, conj (a 0) * p.1 + p.2)
  have hE : Measurable E := (measurable_pi_apply 0).prodMk
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ)
  have hR : Measurable R := Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have hS : Measurable S := (continuous_const.mul continuous_id).measurable
  have hT : Measurable T := measurable_fst.prodMk ((measurable_const.mul measurable_fst).add measurable_snd)
  have hEM : μ.map E = (circularGaussian σ).prod ν := by
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ circularGaussian σ) 0).map_eq
    have hFun : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℂ) 0 :
        (Fin (n + 2) → ℂ) → ℂ × (Fin (n + 1) → ℂ)) = E := by
      funext z
      apply Prod.ext rfl
      funext j
      change z ((0 : Fin (n + 2)).succAbove j) = z j.succ
      rw [Fin.succAbove_zero]
    rw [hFun] at h
    exact h
  have hRead : (fun z : Fin (n + 2) → ℂ ↦ (z 0, ∑ j, conj (a j) * z j)) =
      (T ∘ Prod.map id R) ∘ E := by
    funext z
    simp only [Fin.sum_univ_succ, Function.comp_def, E, R, T, Prod.map_apply, id_eq]
  change μ.map (fun z ↦ (z 0, ∑ j, conj (a j) * z j)) = _
  rw [hRead, ← Measure.map_map (hT.comp (measurable_id.prodMap hR)) hE, hEM,
    ← Measure.map_map hT (measurable_id.prodMap hR), ← Measure.map_prod_map _ _ measurable_id hR,
    Measure.map_id, show ν.map R = (circularGaussian σ).map S from
      map_circularGaussian_pi_directionProjection σ (a ∘ Fin.succ)]
  have hProd : (circularGaussian σ).prod ((circularGaussian σ).map S) =
      (circularGaussianPair σ).map (Prod.map id S) := by
    unfold circularGaussianPair
    rw [← Measure.map_prod_map _ _ measurable_id hS, Measure.map_id]
  rw [hProd, Measure.map_map hT (measurable_id.prodMap hS)]
  rfl


theorem map_circularGaussianPair_squaredProjection_eq_of_norm_eq (σ : ℝ≥0)
    (c c' : ℂ) (hc : ‖c‖ = ‖c'‖) (d : ℝ) :
    (circularGaussianPair σ).map (gaussianPairSquaredProjection c d) =
      (circularGaussianPair σ).map (gaussianPairSquaredProjection c' d) := by
  by_cases h0 : c' = 0
  · have h : c = c' := by rw [h0, ← norm_eq_zero, hc, h0, norm_zero]
    rw [h]
  let e := c / c'
  have he : ‖e‖ = 1 := by
    rw [show e = c / c' from rfl, norm_div, hc, div_self (norm_ne_zero_iff.mpr h0)]
  have he₀ : ‖e‖₊ = 1 := Subtype.ext he
  let S (z : ℂ) := z * e
  let R : ℂ × ℂ → ℂ × ℂ := Prod.map S id
  have hS : Measurable S := (continuous_id.mul continuous_const).measurable
  have hR : Measurable R := hS.prodMap measurable_id
  have hRM : (circularGaussianPair σ).map R = circularGaussianPair σ := by
    unfold circularGaussianPair
    rw [← Measure.map_prod_map _ _ hS measurable_id, Measure.map_id, circularGaussian_map_mul_unit σ e he₀]
  have hRead : gaussianPairSquaredProjection c d = gaussianPairSquaredProjection c' d ∘ R := by
    funext z
    apply Prod.ext
    · change ‖z.1‖ ^ 2 = ‖z.1 * e‖ ^ 2
      rw [norm_mul, he, mul_one]
    · have h : c' * e = c := by change c' * (c / c') = c; field_simp
      change ‖c * z.1 + (d : ℂ) * z.2‖ ^ 2 = ‖c' * (z.1 * e) + (d : ℂ) * z.2‖ ^ 2
      rw [mul_comm z.1 e, ← mul_assoc, h]
  rw [hRead, ← Measure.map_map (continuous_gaussianPairSquaredProjection c' d).measurable hR, hRM]

end NHBandPoisson
