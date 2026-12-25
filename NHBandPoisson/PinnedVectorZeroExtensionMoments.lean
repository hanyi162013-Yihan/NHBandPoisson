module

public import NHBandPoisson.PinnedProductExtension
public import NHBandPoisson.FractionalProductEnvelope

/-! The full vector's tail bounds its difference from the zero
extension at every site outside a shared interval. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {W ℓ r : ℕ}

theorem lintegral_extendBandVector_and_sub_le
    (μ : Measure Ω) (ν : Measure Ω') (F : Ω → BandVector W ℓ) (G : Ω' → BandVector W r)
    (M : Ω → Ω') (hM : MeasurePreserving M μ ν)
    (e : Site W r ↪ Site W ℓ) (hG : ∀ y, Measurable (fun ω ↦ G ω y))
    (d : Site W ℓ → ℕ) (d' : Site W r → ℕ) (D : ℕ)
    (hDist : ∀ y, d (e y)≤d' y) (hExt : ∀ x∉Set.range e, D≤d x)
    {q P t : ℝ} (hq : 0<q) (hP : 0≤P) (ht : 0≤t)
    (hFull : ∀ x, (∫⁻ ω, scalarSquarePower q (F ω x) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*d x)))
    (hSub : ∀ y, (∫⁻ ω, scalarSquarePower q (G ω y) ∂ν)≤ENNReal.ofReal (P*Real.exp (-t*d' y)))
    (hNear : ∀ y, (∫⁻ ω, scalarSquarePower q (F ω (e y)-G (M ω) y) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*D)))
    (x : Site W ℓ) :
    ((∫⁻ ω, scalarSquarePower q (extendBandVector e (G (M ω)) x) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*d x))) ∧
    ((∫⁻ ω, scalarSquarePower q (F ω x-extendBandVector e (G (M ω)) x) ∂μ)≤ENNReal.ofReal (P*Real.exp (-t*D))) := by
  have hExp {u v : ℕ} (h : u≤v) : ENNReal.ofReal (P*Real.exp (-t*v))≤ENNReal.ofReal (P*Real.exp (-t*u)) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP)
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.2 h) (neg_nonpos.mpr ht)
  by_cases hx : x∈Set.range e
  · obtain ⟨y,rfl⟩ := hx
    simp only [extendBandVector_apply_embedding]
    refine ⟨?_,hNear y⟩
    let K (ω : Ω') := scalarSquarePower q (G ω y)
    have hK : Measurable K := (measurable_scalarSquarePower q).comp (hG y)
    exact (hM.lintegral_comp hK).trans_le ((hSub y).trans (hExp (hDist y)))
  · have he (ω : Ω) : extendBandVector e (G (M ω)) x=0 := extendBandVector_apply_exterior e _ hx
    have h0 : scalarSquarePower q 0=0 := by
      rw [scalarSquarePower_eq_ofReal_norm_rpow,norm_zero,Real.zero_rpow (by positivity),ENNReal.ofReal_zero]
    simp only [he,h0,lintegral_zero,zero_le,sub_zero,true_and]
    exact (hFull x).trans (hExp (hExt x hx))

end NHBandPoisson
