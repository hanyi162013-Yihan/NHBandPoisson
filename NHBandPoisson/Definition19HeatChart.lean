module

public import NHBandPoisson.CrossoverCompactHeatChartFirstOrder
public import NHBandPoisson.CrossoverCompactHeatBlockProducts

/-! The spectral heat step and the Gaussian exponential step in Frobenius
coordinates agree to first order against every continuous test. The
contribution outside a fixed chart is quadratic in time. Inside the chart,
subtracting the test value at the identity cancels the first-order density
correction in the limit. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "V[" k "]" => (Fin k×Fin k → ℝ)
local notation "γ[" k "]" => Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)
local notation "E[" k "]" => fun t : ℝ ↦ @ginibreHermitianCoordinateExp k ∘ crossoverCompactHeatCoordinates t
local notation "η[" k "]" => fun t : ℝ ↦ (crossoverCompactHeatLaw k t : Measure G[k])

private theorem definition19_heat_chart_error (k : ℕ) (hk : 0 < k)
    (f : G[k] → ℝ) (hf : Continuous f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    ∃ r₀ > 0, ∀ {r : ℝ}, 0 < r → r ≤ r₀ → ∃ S C : ℝ, 0 < S ∧ ∀ {t : ℝ}, 0 < t → t ≤ S →
      ‖(∫ u, f u ∂(η[k]) t) - (∫ x, crossoverCompactHeatGaussianChart t r x * f ((E[k]) t x) ∂γ[k])‖
        ≤ C * t^2 := by
  obtain ⟨r₀,hr₀,hLaw⟩ := exists_lintegral_crossoverCompactHeatStep_eq_gaussian_chart k
  obtain ⟨S,s,_,hS,hs,_,hLog⟩ := exists_crossoverCompactHeatGaussianDensity_log_le k
  refine ⟨min r₀ s, lt_min hr₀ hs, ?_⟩
  intro r hr hr'
  obtain ⟨T,C,hT,hC,hTail⟩ := exists_crossoverCompactHeatChart_tail_le k hk hr
  refine ⟨min S T, B*C, lt_min hS hT, ?_⟩
  intro t ht ht'
  dsimp only
  rw [coe_crossoverCompactHeatLaw_of_pos k ht]
  let μ := (complexUnitaryHaar (Fin k)).withDensity (ginibreSpectralHeatKernel k t)
  let : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreSpectralHeatStep k t ht
  let D := crossoverCompactHeatGaussianChart (k:=k) t r
  let A := {x : V[k] | t*(∑ p,x p^2)<r}
  let e := (E[k]) t
  have he : Measurable e := (continuous_ginibreHermitianCoordinateExp.comp
    (continuous_crossoverCompactHeatCoordinates t)).measurable
  have hD : Measurable D := measurable_crossoverCompactHeatGaussianChart _ _
  have hD₀ (x : V[k]) : 0 ≤ D x := by
    dsimp only [D,crossoverCompactHeatGaussianChart]
    split_ifs with hx
    · exact (hLog t ht (ht'.trans (min_le_left _ _)) x (hx.trans_le (hr'.trans (min_le_right _ _)))).1.le
    · exact le_rfl
  have hA : MeasurableSet A := measurableSet_lt
    ((Finset.measurable_fun_sum _ fun p _ ↦ (measurable_pi_apply p).pow_const 2).const_mul t)
    measurable_const
  obtain ⟨hSet,_,hI⟩ := hLaw r (hr'.trans (min_le_left _ _)) t ht
  have hMap : μ.restrict (e '' A) = (γ[k].withDensity (fun x ↦ ENNReal.ofReal (D x))).map e := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg he, lintegral_withDensity_eq_lintegral_mul _ hD.ennreal_ofReal
      (show Measurable (fun x ↦ g (e x)) from hg.comp he),
      hI g hg, ← lintegral_indicator hA]
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ A
    · have hd : D x = crossoverCompactHeatGaussianDensity t x := ite_eq_left hx
      rw [indicator_of_mem hx, hd]
    · have hd : D x = 0 := ite_eq_right hx
      rw [indicator_of_notMem hx, hd, ENNReal.ofReal_zero, zero_mul]
  have hIntegral : (∫ u in e '' A, f u ∂μ) = ∫ x, D x * f (e x) ∂γ[k] := by
    rw [hMap, integral_map he.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hD₀ _), smul_eq_mul]
  have hTail' : μ.real ((e '' A)ᶜ) ≤ C*t^2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTail ht (ht'.trans (min_le_right _ _)))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hi : Integrable f μ := (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
  rw [← hIntegral, ← integral_add_compl hSet hi, add_sub_cancel_left, mul_assoc]
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun u _ ↦ hB u)).trans
    (mul_le_mul_of_nonneg_left hTail' ((norm_nonneg _).trans (hB 1)))

private theorem definition19_heat_chart_centered (k : ℕ) (hk : 0 < k)
    (f : G[k] → ℝ) (hf : Continuous f) (h₀ : f 1 = 0) :
    Tendsto (fun t : ℝ ↦ ((∫ u, f u ∂(η[k]) t) -
      (∫ x, f ((E[k]) t x) ∂γ[k]))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨B,hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hB (u : G[k]) : ‖f u‖ ≤ B := hB' u (mem_univ _)
  obtain ⟨r₁,hr₁,hErr⟩ := definition19_heat_chart_error k hk f hf hB
  obtain ⟨T,r₀,C,hT,hr₀,_,hBound⟩ := exists_ae_bound_crossoverCompactHeatChartFirstOrder k
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨S,A,hS,hChart⟩ := hErr hr (min_le_right _ _)
  let g (t : ℝ) (x : V[k]) := f ((E[k]) t x)
  let D (t : ℝ) := crossoverCompactHeatGaussianChart (k:=k) t r
  let R (t : ℝ) (x : V[k]) := crossoverCompactHeatChartFirstOrder t r x * g t x
  let M (x : V[k]) := (2*C+r⁻¹)*(1+∑ p,x p^2)
  have hM : Integrable (fun x ↦ M x * B) γ[k] := by
    have hLp : MemLp (fun x : V[k] ↦ ∑ p,x p^2) 2 γ[k] := by
      have h (i : Fin k×Fin k) : MemLp (fun x : V[k] ↦ x i^2) 2 γ[k] :=
        (memLp_sq_gaussianReal_zero 1).comp_measurePreserving (measurePreserving_eval _ i)
      simpa only [Finset.sum_apply] using memLp_finsetSum (s:=Finset.univ) (fun i _ ↦ h i)
    exact (((integrable_const 1).add (hLp.integrable (by norm_num))).const_mul _).mul_const B
  have hg (t : ℝ) : Continuous (g t) :=
    hf.comp (continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates t))
  have hgI (t : ℝ) : Integrable (g t) γ[k] :=
    (integrable_const B).mono' (hg t).aestronglyMeasurable (ae_of_all _ fun _ ↦ hB _)
  have hR (t : ℝ) : AEStronglyMeasurable (R t) γ[k] :=
    ((measurable_crossoverCompactHeatChartFirstOrder _ _).mul (hg t).measurable).aestronglyMeasurable
  have ht₀ : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ T :=
    Eventually.and self_mem_nhdsWithin (ht₀.eventually_le_const hT)
  have hUp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂γ[k], ‖R t x‖ ≤ M x * B := by
    filter_upwards [hSmall] with t ht
    refine ae_of_all _ fun x ↦ ?_
    unfold R
    rw [norm_mul]
    exact mul_le_mul (hBound ht.1 ht.2 hr (min_le_left _ _) x) (hB _) (norm_nonneg _)
      ((norm_nonneg _).trans (hBound ht.1 ht.2 hr (min_le_left _ _) x))
  have hPoint (x : V[k]) : Tendsto (fun t ↦ R t x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t ↦ crossoverCompactHeatCoordinates t x) := by
      unfold crossoverCompactHeatCoordinates
      fun_prop
    have hZero : crossoverCompactHeatCoordinates 0 x = 0 := by
      ext p
      simp [crossoverCompactHeatCoordinates]
    have hlim : Tendsto (fun t ↦ g t x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := ((hf.comp (continuous_ginibreHermitianCoordinateExp.comp hc)).tendsto 0).comp ht₀
      simpa only [g, Function.comp_def, hZero, ginibreHermitianCoordinateExp_zero, h₀] using h
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t ↦ M x * ‖g t x‖) (𝓝[>] (0:ℝ)) (𝓝 0) by
      simpa only [norm_zero,mul_zero] using hlim.norm.const_mul (M x))
    filter_upwards [hSmall] with t ht
    unfold R
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound ht.1 ht.2 hr (min_le_left _ _) x) (norm_nonneg _)
  have hLim : Tendsto (fun t ↦ ∫ x, R t x ∂γ[k]) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M x * B) (Eventually.of_forall hR) hUp hM (ae_of_all _ hPoint)
  have hTail : Tendsto (fun t ↦ ((∫ u, f u ∂(η[k]) t) -
      (∫ x, D t x * g t x ∂γ[k]))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun t ↦ A*t) (𝓝[>] (0:ℝ)) (𝓝 0) by
      simpa only [mul_zero] using ht₀.const_mul A)
    filter_upwards [hSmall, ht₀.eventually_le_const hS] with t ht hs
    rw [norm_div, Real.norm_eq_abs t, abs_of_pos ht.1, div_le_iff₀ ht.1, mul_assoc, ← sq]
    exact hChart ht.1 hs
  have hBoth := hTail.add hLim
  rw [add_zero] at hBoth
  apply hBoth.congr'
  filter_upwards [hSmall,hUp] with t ht hu
  have hI : Integrable (R t) γ[k] := hM.mono' (hR t) hu
  have hD : (∫ x, D t x * g t x ∂γ[k]) = t * (∫ x, R t x ∂γ[k]) + ∫ x, g t x ∂γ[k] := by
    rw [← integral_const_mul, ← integral_add (hI.const_mul t) (hgI t)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change D t x * g t x = t * (((D t x - 1) / t) * g t x) + g t x
    field_simp [ht.1.ne']
    ring
  rw [hD]
  field_simp [ht.1.ne']
  ring

/-- Against every continuous test the free heat law differs by o(t) from
the exponential of a standard Gaussian in Frobenius coordinates at scale √t. -/
theorem definition19_heat_chart (k : ℕ) (hk : 0 < k)
    (f : ComplexUnitary (Fin k) → ℝ) (hf : Continuous f) :
    Tendsto (fun t : ℝ ↦ ((∫ u, f u ∂(crossoverCompactHeatLaw k t : Measure (ComplexUnitary (Fin k)))) -
      (∫ x, f (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x))
        ∂Measure.pi (fun _ : Fin k×Fin k ↦ gaussianReal 0 1)))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := definition19_heat_chart_centered k hk (fun u ↦ f u - f 1)
    (hf.sub continuous_const) (sub_self _)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply h.congr
  intro t
  have hi : Integrable f ((η[k]) t) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun u ↦ hB u (mem_univ _))
  have he : Continuous ((E[k]) t) :=
    continuous_ginibreHermitianCoordinateExp.comp (continuous_crossoverCompactHeatCoordinates t)
  have hg : Integrable (fun x ↦ f ((E[k]) t x)) γ[k] :=
    (integrable_const B).mono' (hf.comp he).aestronglyMeasurable (ae_of_all _ fun x ↦ hB _ (mem_univ _))
  rw [integral_sub hi (integrable_const _), integral_sub hg (integrable_const _),
    integral_const, integral_const, probReal_univ, probReal_univ, sub_sub_sub_cancel_right]
  rfl

end NHBandPoisson
