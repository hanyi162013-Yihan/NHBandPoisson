module

public import NHBandPoisson.CompactTestDilation
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! Vanishing changes in scale preserve deterministic vague convergence
of finite configurations. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported BigOperators

namespace NHBandPoisson.PlanarVagueMeasure

theorem tendsto_ofFinite_dilation_of_tendsto
    {J : ℕ → Type*} [∀ n,Fintype (J n)] (x : ∀ n,J n → ℂ) {p : PlanarVagueMeasure}
    (hx : Tendsto (fun n ↦ ofFinite (x n)) atTop (𝓝 p)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n ↦ ofFinite (fun j ↦ (r n:ℂ)*x n j)) atTop (𝓝 p) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  have hTest := tendsto_iff_testIntegral.mp hx
  obtain ⟨b,hb,hBc,_,_,hApprox⟩ := exists_compactTest_dilation_bound hr f.continuous f.hasCompactSupport
  let g : C_c(ℂ,ℝ) := ⟨⟨b,hb⟩,hBc⟩
  let C := |testIntegral g p|+1
  have hC : 0<C := by positivity
  have hGC : testIntegral g p<C := by linarith only [le_abs_self (testIntegral g p)]
  have hMass : ∀ᶠ n in atTop,(∑ j,b (x n j))≤C := by
    filter_upwards [(tendsto_order.mp (hTest g)).2 C hGC] with n hn
    rw [testIntegral_ofFinite] at hn
    exact hn.le
  have hGap : Tendsto (fun n ↦ testIntegral f (ofFinite (fun j ↦ (r n:ℂ)*x n j))-
      testIntegral f (ofFinite (x n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(2*C)
    have hη : 0<η := by unfold η; positivity
    filter_upwards [hMass,hApprox η hη] with n hM hA
    rw [Real.dist_eq,sub_zero,testIntegral_ofFinite,testIntegral_ofFinite,← Finset.sum_sub_distrib]
    calc
      _≤∑ j,|f ((r n:ℂ)*x n j)-f (x n j)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ j,η*b (x n j) := Finset.sum_le_sum fun j _ ↦ hA (x n j)
      _≤η*C := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hM hη.le
      _=ε/2 := by unfold η; field_simp [hC.ne']
      _<ε := by linarith
  simpa only [sub_add_cancel,zero_add] using hGap.add (hTest f)

end NHBandPoisson.PlanarVagueMeasure
