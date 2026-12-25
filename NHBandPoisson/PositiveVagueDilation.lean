module

public import NHBandPoisson.PlanarVagueProperMap
public import NHBandPoisson.CompactTestDilation
public import NHBandPoisson.PoissonMatchingVagueConvergence

/-! Positive dilation is jointly continuous in the scale and in the
locally finite measure under vague convergence. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

theorem isProperMap_positiveSmul (r : Ioi (0:ℝ)) :
    IsProperMap (fun w : ℂ ↦ (r:ℝ) • w) :=
  (Homeomorph.smulOfNeZero (r:ℝ) r.property.ne').isProperMap

def dilate (r : Ioi (0:ℝ)) (p : PlanarVagueMeasure) : PlanarVagueMeasure :=
  mapProper (isProperMap_positiveSmul r) p

theorem continuous_dilate_fixed (r : Ioi (0:ℝ)) : Continuous (dilate r) :=
  continuous_mapProper (isProperMap_positiveSmul r)

theorem testIntegral_dilate (r : Ioi (0:ℝ)) (p : PlanarVagueMeasure) (f : C_c(ℂ,ℝ)) :
    testIntegral f (dilate r p) = ∫ w,f ((r:ℝ) • w) ∂p.measure :=
  testIntegral_mapProper (isProperMap_positiveSmul r) f p

theorem dilate_comp (a b : Ioi (0:ℝ)) (p : PlanarVagueMeasure) :
    dilate a (dilate b p)=dilate ⟨(a:ℝ)*(b:ℝ),mul_pos a.property b.property⟩ p := by
  apply ext_measure
  change (p.measure.map (fun w : ℂ ↦ (b:ℝ) • w)).map (fun w : ℂ ↦ (a:ℝ) • w)=
    p.measure.map (fun w : ℂ ↦ ((a:ℝ)*(b:ℝ)) • w)
  rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
  congr 1
  funext w
  exact smul_smul (a:ℝ) (b:ℝ) w

theorem tendsto_dilate_of_scale_tendsto_one {ι : Type*} {l : Filter ι}
    {r : ι → Ioi (0:ℝ)} (hr : Tendsto (fun n ↦ (r n:ℝ)) l (𝓝 1))
    {p : ι → PlanarVagueMeasure} {q : PlanarVagueMeasure} (hp : Tendsto p l (𝓝 q)) :
    Tendsto (fun n ↦ dilate (r n) (p n)) l (𝓝 q) := by
  apply tendsto_iff_testIntegral.mpr
  intro f
  have hTest := tendsto_iff_testIntegral.mp hp
  obtain ⟨b,hb,hBc,_,_,hApprox⟩ := exists_compactTest_dilation_bound hr f.continuous f.hasCompactSupport
  let g : C_c(ℂ,ℝ) := ⟨⟨b,hb⟩,hBc⟩
  let C := |testIntegral g q|+1
  have hC : 0<C := by positivity
  have hGC : testIntegral g q<C := by linarith only [le_abs_self (testIntegral g q)]
  have hMass : ∀ᶠ n in l,testIntegral g (p n)≤C :=
    ((tendsto_order.mp (hTest g)).2 C hGC).mono fun _ h ↦ h.le
  have hGap : Tendsto (fun n ↦ testIntegral f (dilate (r n) (p n))-testIntegral f (p n)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(2*C)
    have hη : 0<η := by unfold η; positivity
    filter_upwards [hMass,hApprox η hη] with n hM hA
    rw [Real.dist_eq,sub_zero,testIntegral_dilate]
    let F := properMapVagueTest (isProperMap_positiveSmul (r n)) f
    have hD : |(∫ w,F w ∂(p n).measure)-(∫ w,f w ∂(p n).measure)|≤η*testIntegral g (p n) := by
      rw [← integral_sub F.integrable f.integrable,← Real.norm_eq_abs]
      change ‖∫ w,F w-f w ∂(p n).measure‖≤η*∫ w,g w ∂(p n).measure
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le (g.integrable.const_mul _)
      apply ae_of_all
      intro w
      change ‖f ((r n:ℝ) • w)-f w‖≤η*b w
      rw [Complex.real_smul,Real.norm_eq_abs]
      exact hA w
    change |(∫ w,F w ∂(p n).measure)-(∫ w,f w ∂(p n).measure)|<ε
    calc
      _≤η*testIntegral g (p n) := hD
      _≤η*C := mul_le_mul_of_nonneg_left hM hη.le
      _=ε/2 := by unfold η; field_simp [hC.ne']
      _<ε := half_lt_self hε
  simpa only [sub_add_cancel,zero_add] using hGap.add (hTest f)

theorem tendsto_dilate {ι : Type*} {l : Filter ι}
    {r : ι → Ioi (0:ℝ)} {a : Ioi (0:ℝ)} (hr : Tendsto r l (𝓝 a))
    {p : ι → PlanarVagueMeasure} {q : PlanarVagueMeasure} (hp : Tendsto p l (𝓝 q)) :
    Tendsto (fun n ↦ dilate (r n) (p n)) l (𝓝 (dilate a q)) := by
  let t n : Ioi (0:ℝ) := ⟨(r n:ℝ)/(a:ℝ),div_pos (r n).property a.property⟩
  have hr' : Tendsto (fun n ↦ (r n:ℝ)) l (𝓝 (a:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hr
  have ht : Tendsto (fun n ↦ (t n:ℝ)) l (𝓝 1) := by
    simpa only [t,div_self a.property.ne'] using hr'.div_const (a:ℝ)
  have hp' : Tendsto (fun n ↦ dilate a (p n)) l (𝓝 (dilate a q)) :=
    (continuous_dilate_fixed a).continuousAt.tendsto.comp hp
  refine (tendsto_dilate_of_scale_tendsto_one ht hp').congr' (Eventually.of_forall fun n ↦ ?_)
  rw [dilate_comp]
  have he : (⟨(t n:ℝ)*(a:ℝ),mul_pos (t n).property a.property⟩ : Ioi (0:ℝ))=r n := by
    apply Subtype.ext
    exact div_mul_cancel₀ (r n:ℝ) a.property.ne'
  rw [he]

theorem continuous_dilate : Continuous (fun p : Ioi (0:ℝ) × PlanarVagueMeasure ↦ dilate p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_dilate continuous_fst.continuousAt.tendsto continuous_snd.continuousAt.tendsto

end NHBandPoisson.PlanarVagueMeasure
