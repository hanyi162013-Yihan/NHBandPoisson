module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The bounded orbital replacement and a second-moment chart bound retain
tightness of the absolute shifted angular weights on compact path space. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 10000000 in
theorem exists_crossoverSourceCompact_absoluteTightness_of_weightedMean
    {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (ν : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (ν n)]
    (p : ∀ n,Ω n→Y) (hp : ∀ n,Measurable (p n))
    {P : ProbabilityMeasure Y}
    (hP : Tendsto (fun n ↦ ProbabilityMeasure.map (⟨ν n,inferInstance⟩ : ProbabilityMeasure (Ω n)) (p n)) atTop (𝓝 P))
    (w : ∀ n,Ω n→ℝ) (hw : ∀ n,Measurable (w n)) (hw₀ : ∀ n x,0≤w n x)
    (a b : ∀ n,Ω n→ℂ) (ha : ∀ n,Measurable (a n)) (hb : ∀ n,Measurable (b n))
    {B C : ℝ} (hC : 0≤C) (hbB : ∀ n x,‖b n x‖≤B)
    (hSq : ∀ᶠ n in atTop,Integrable (fun x ↦ (w n x)^2) (ν n) ∧
      (∫ x,(w n x)^2 ∂ν n)≤C)
    (hI : ∀ᶠ n in atTop,Integrable (w n) (ν n) ∧
      Integrable (fun x ↦ w n x*‖a n x‖) (ν n))
    (hErr : Tendsto (fun n ↦ ∫ x,w n x*‖a n x-b n x‖ ∂ν n) atTop (𝓝 0)) :
    ∃ M≥0,
      (∀ᶠ n in atTop,(∫ x,w n x*‖a n x‖ ∂ν n)≤M) ∧
      ∀ ε>0,∃ K : Set Y,IsCompact K ∧
        ∀ᶠ n in atTop,(∫ x in (p n) ⁻¹' Kᶜ,w n x*‖a n x‖ ∂ν n)≤ε := by
  let e n (x : Ω n) := w n x*‖a n x-b n x‖
  have hEstimate : ∀ᶠ n in atTop,∀ s : Set (Ω n),MeasurableSet s →
      ∀ δ>0,(∫ x in s,w n x*‖a n x‖ ∂ν n)≤
        (∫ x,e n x ∂ν n)+δ*C+(B^2/(4*δ))*(ν n).real s := by
    filter_upwards [hSq,hI] with n hSq' hI' s hs δ hδ
    have he₀ (x : Ω n) : 0≤e n x := mul_nonneg (hw₀ n x) (norm_nonneg _)
    have he : Integrable (e n) (ν n) :=
      (hI'.2.add (hI'.1.mul_const B)).mono'
        ((hw n).mul ((ha n).sub (hb n)).norm).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (he₀ x)]
          calc
            _ ≤ w n x*(‖a n x‖+‖b n x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw₀ n x)
            _ ≤ w n x*(‖a n x‖+B) := mul_le_mul_of_nonneg_left
              (add_le_add_right (hbB n x) _) (hw₀ n x)
            _ = _ := mul_add ..)
    have hPt (x : Ω n) : w n x*‖a n x‖≤e n x+δ*(w n x)^2+B^2/(4*δ) := by
      have hA : ‖a n x‖≤‖a n x-b n x‖+B := by
        calc
          ‖a n x‖=‖a n x-b n x+b n x‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (hbB n x) _)
      have hE : w n x*B-δ*(w n x)^2≤B^2/(4*δ) := by
        apply (le_div_iff₀ (show 0<4*δ by positivity)).mpr
        nlinarith only [sq_nonneg (2*δ*w n x-B)]
      have := mul_le_mul_of_nonneg_left hA (hw₀ n x)
      dsimp only [e]
      linarith only [this,hE,mul_add (w n x) ‖a n x-b n x‖ B]
    have hConst : (∫ _ in s,B^2/(4*δ) ∂ν n)=(B^2/(4*δ))*(ν n).real s := by
      rw [integral_const,smul_eq_mul,Measure.real,Measure.real,Measure.restrict_apply_univ]
      ring
    have hDom : Integrable (fun x : Ω n ↦ e n x+δ*(w n x)^2+B^2/(4*δ)) (ν n) :=
      (he.add (hSq'.1.const_mul δ)).add (integrable_const _)
    calc
      _ ≤ ∫ x in s,e n x+δ*(w n x)^2+B^2/(4*δ) ∂ν n :=
        integral_mono hI'.2.integrableOn hDom.integrableOn hPt
      _ = (∫ x in s,e n x ∂ν n)+δ*(∫ x in s,(w n x)^2 ∂ν n)+(B^2/(4*δ))*(ν n).real s := by
        have hE : Integrable (fun x : Ω n ↦ e n x+δ*(w n x)^2) ((ν n).restrict s) :=
          he.integrableOn.add (hSq'.1.integrableOn.const_mul δ)
        rw [integral_add hE (integrable_const _),
          integral_add he.integrableOn (hSq'.1.integrableOn.const_mul δ),integral_const_mul,hConst]
      _ ≤ _ := by
        apply add_le_add_left
        apply add_le_add
        · exact setIntegral_le_integral he (ae_of_all _ he₀)
        · exact mul_le_mul_of_nonneg_left
            ((setIntegral_le_integral hSq'.1 (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hSq'.2) hδ.le
  refine ⟨1+C+B^2/4,by positivity,?_,?_⟩
  · filter_upwards [hEstimate,hErr.eventually_le_const zero_lt_one] with n hn hEn
    have h := hn univ MeasurableSet.univ 1 zero_lt_one
    rw [Measure.restrict_univ,one_mul,mul_one,probReal_univ,mul_one] at h
    exact h.trans (by linarith)
  · intro ε hε
    let δ := ε/(4*(C+1))
    have hδ : 0<δ := by positivity
    let r := ε*δ/(B^2+1)
    have hr : 0<r := by positivity
    let μ (n : ℕ) : ProbabilityMeasure Y := ProbabilityMeasure.map (⟨ν n,inferInstance⟩ : ProbabilityMeasure (Ω n)) (p n)
    have hT := isTightMeasureSet_of_isCompact_closure hP.isCompact_insert_range.closure
    obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT
      (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
    refine ⟨K,hK,?_⟩
    filter_upwards [hEstimate,hErr.eventually_le_const (half_pos hε)] with n hn hEn
    let s := (p n) ⁻¹' Kᶜ
    have hK' := hK.isClosed.measurableSet.compl
    have hs : MeasurableSet s := hp n hK'
    have hM : (ν n).real s≤r := by
      apply ENNReal.toReal_le_of_le_ofReal hr.le
      have hμ : (μ n:Measure Y)∈{((Q : ProbabilityMeasure Y):Measure Y) | Q ∈ insert P (range μ)} :=
        ⟨μ n,mem_insert_of_mem _ (mem_range_self n),rfl⟩
      have h := hTail _ hμ
      change ((ν n).map (p n)) Kᶜ≤_ at h
      rw [Measure.map_apply (hp n) hK'] at h
      exact h
    have hD : δ*C≤ε/4 := by
      have h := div_mul_cancel₀ ε (show (4*(C+1):ℝ)≠0 by positivity)
      change δ*(4*(C+1))=ε at h
      nlinarith only [h,mul_nonneg hδ.le (show (0:ℝ)≤4 by norm_num)]
    have hR : B^2/(4*δ)*(ν n).real s≤ε/4 := by
      refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
      have hEq : B^2/(4*δ)*r=(ε/4)*(B^2/(B^2+1)) := by
        dsimp only [r]
        field_simp [hδ.ne',show B^2+1≠0 by positivity]
      rw [hEq]
      nth_rw 2 [← mul_one (ε/4)]
      exact mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
    exact (hn s hs δ hδ).trans (by linarith only [hEn,hD,hR])

end NHBandPoisson
