module

public import NHBandPoisson.CrossoverArcPhysicalProductMoments
public import NHBandPoisson.WeakComplexFirstMoment

/-! Passing a winding-weighted second-moment bound to a signed first moment
also allows changing the observable on sets of vanishing probability. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tsum_crossoverArcWindingFirstMoment_of_weightedSq
    {X : ℕ→Type} [∀ n,MeasurableSpace (X n)] (μ : ∀ n,ProbabilityMeasure (X n))
    (D : ℤ→ProbabilityMeasure ℂ) (U F : ∀ n,ℤ→X n→ℂ) (S : ∀ n,ℤ→Set (X n))
    (v : ℕ→ℤ→ℝ) (v₀ g : ℤ→ℝ) (hg : Summable g)
    (hv₀ : ∀ m,0<v₀ m) (hv : ∀ m,Tendsto (fun n ↦ v n m) atTop (𝓝 (v₀ m)))
    (hU : ∀ n m,Measurable (U n m)) (hF : ∀ n m,Measurable (F n m))
    (hLaw : ∀ m,Tendsto (fun n ↦ (μ n).map (U n m)) atTop (𝓝 (D m)))
    (hSame : ∀ n m x,x∈S n m → F n m x=U n m x)
    (hBad : ∀ m,Tendsto (fun n ↦ (μ n : Measure (X n)).real (S n m)ᶜ) atTop (𝓝 0))
    {K : ℝ}
    (hSq : ∀ᶠ n in atTop,∀ m,0≤v n m ∧ v n m≤g m ∧
      Integrable (fun x ↦ ‖F n m x‖^2) (μ n : Measure (X n)) ∧
      v n m*(∫ x,‖F n m x‖^2 ∂(μ n : Measure (X n)))≤K*g m) :
    Tendsto (fun n ↦ ∑' m : ℤ,(v n m:ℂ)*∫ x,F n m x ∂(μ n : Measure (X n))) atTop
      (𝓝 (∑' m : ℤ,(v₀ m:ℂ)*∫ z : ℂ,z ∂(D m : Measure ℂ))) := by
  apply tendsto_tsum_of_dominated_convergence (hg.mul_left (1+K))
  · intro m
    have hlim := tendsto_probabilityMeasure_map_of_coupling_tail μ (fun n ↦ hU n m) (fun n ↦ hF n m) (hLaw m) (by
      intro e he
      apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (hBad m)
      intro n
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx hxS
      change e<dist (F n m x) (U n m x) at hx
      rw [hSame n m x hxS,dist_self] at hx
      exact (not_lt_of_ge he.le) hx)
    let q := v₀ m/2
    have hq : 0<q := half_pos (hv₀ m)
    obtain ⟨_,hInt⟩ := integrable_and_tendsto_integral_id_complex_of_weak_square_bound hlim (B:=K*g m/q) (by
      filter_upwards [hSq,(hv m).eventually (Ioi_mem_nhds (half_lt_self (hv₀ m)))] with n hn hvn
      obtain ⟨_,_,hi,hub⟩ := hn m
      have hc : Continuous (fun z : ℂ ↦ ‖z‖^2) := continuous_norm.pow 2
      have hM := hc.aestronglyMeasurable (μ:=(μ n : Measure (X n)).map (F n m))
      rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hM (hF n m).aemeasurable,
        integral_map (hF n m).aemeasurable hM]
      refine ⟨hi,(le_div_iff₀ hq).mpr ?_⟩
      rw [mul_comm _ q]
      exact (mul_le_mul_of_nonneg_right (le_of_lt hvn) (integral_nonneg fun _ ↦ sq_nonneg _)).trans hub)
    apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv m)).mul hInt).congr
    intro n
    dsimp only [Function.comp_apply]
    rw [ProbabilityMeasure.toMeasure_map]
    exact congrArg (fun z : ℂ ↦ (v n m:ℂ)*z) (integral_map (hF n m).aemeasurable (continuous_id : Continuous (fun z : ℂ ↦ z)).aestronglyMeasurable)
  · filter_upwards [hSq] with n hn m
    obtain ⟨hv,hg,hi,hub⟩ := hn m
    have hb (x : X n) : ‖F n m x‖≤1+‖F n m x‖^2 := by nlinarith only [sq_nonneg (‖F n m x‖-1),norm_nonneg (F n m x)]
    have hdom := (integrable_const (μ:=(μ n : Measure (X n))) (1:ℝ)).add hi
    have hnorm := hdom.mono' (hF n m).norm.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hb x)
    have hI := (norm_integral_le_integral_norm (F n m)).trans (integral_mono hnorm hdom hb)
    change ‖∫ x,F n m x ∂(μ n : Measure (X n))‖≤∫ x,(fun _ : X n ↦ (1:ℝ)) x+‖F n m x‖^2 ∂(μ n : Measure (X n)) at hI
    rw [integral_add (integrable_const (1:ℝ)) hi,integral_const,probReal_univ,one_smul] at hI
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hv]
    apply (mul_le_mul_of_nonneg_left hI hv).trans
    rw [mul_add,mul_one,add_mul,one_mul]
    exact add_le_add hg hub

end NHBandPoisson
