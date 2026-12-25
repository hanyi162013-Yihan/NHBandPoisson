module

public import NHBandPoisson.PlanarPoissonWindowCounts
public import NHBandPoisson.MarkedPoissonSpectralProjection
public import Mathlib.Probability.Independence.InfinitePi

/-! Potential sample labels have distinct radial coordinates almost
surely, so the active spectral labels are simple. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonWindow

theorem ae_positions_norm_ne (m : ℕ) (r : ℝ) :
    ∀ᵐ p ∂positions m,‖p.val‖≠r := by
  have hNull : (volume : Measure ℂ) (sphere 0 r)=0 := Measure.addHaar_sphere volume (0:ℂ) r
  simpa only [mem_sphere,dist_zero_right] using ae_positions_avoid_null m isClosed_sphere.measurableSet hNull

theorem ae_law_distinct_norms (m : ℕ) :
    ∀ᵐ p ∂law m,Injective (fun j : ℕ ↦ ‖(p.2 j).val‖) := by
  let ν := positions m
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let D := {p : support m×support m | ‖p.1.val‖=‖p.2.val‖}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun (continuous_subtype_val.norm.measurable.comp measurable_fst)
      (continuous_subtype_val.norm.measurable.comp measurable_snd)
  have hNull : (ν.prod ν) D=0 := by
    rw [Measure.prod_apply hD]
    have hZero (p : support m) : ν (Prod.mk p ⁻¹' D)=0 := by
      have h := ae_positions_norm_ne m ‖p.val‖
      apply measure_eq_zero_iff_ae_notMem.mpr
      exact h.mono (fun q hq he ↦ hq he.symm)
    simp_rw [hZero,lintegral_zero]
  have hOutside : ∀ᵐ p ∂ν.prod ν,p∉D := measure_eq_zero_iff_ae_notMem.mp hNull
  have hArray : ∀ᵐ u ∂μ,Injective (fun j : ℕ ↦ ‖(u j).val‖) := by
    change ∀ᵐ u ∂μ,∀ i j,‖(u i).val‖=‖(u j).val‖ → i=j
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i=j
    · exact ae_of_all _ (fun _ _ ↦ h)
    · have he : μ.map (fun u ↦ (u i,u j))=ν.prod ν :=
        Measure.infinitePi_map_eval_prod (P:=fun _ : ℕ ↦ ν) h
      exact (ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        (he.symm ▸ hOutside)).mono (fun u hu hEq ↦ (hu hEq).elim)
  unfold law
  exact Measure.quasiMeasurePreserving_snd.ae hArray

theorem ae_law_norm_lt_upper (m : ℕ) :
    ∀ᵐ p ∂law m,∀ j,‖(p.2 j).val‖<(m:ℝ)+1 := by
  have hNull : (volume : Measure ℂ) (sphere 0 ((m:ℝ)+1))=0 :=
    Measure.addHaar_sphere volume (0:ℂ) _
  filter_upwards [ae_law_all_positions_avoid_null m isClosed_sphere.measurableSet hNull] with p hp j
  have hNe : ‖(p.2 j).val‖≠(m:ℝ)+1 := by simpa only [mem_sphere,dist_zero_right] using hp j
  exact lt_of_le_of_ne (p.2 j).property.2 hNe

end NHBandPoisson.PlanarPoissonWindow

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_distinct_label_norms :
    ∀ᵐ x ∂law,Injective (fun i : ℕ×ℕ ↦ ‖((x i.1).2 i.2).val‖) := by
  have hWithin : ∀ᵐ x ∂law,∀ m,Injective (fun j : ℕ ↦ ‖((x m).2 j).val‖) := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
      (PlanarPoissonWindow.ae_law_distinct_norms m)
  have hUpper : ∀ᵐ x ∂law,∀ (m j : ℕ),‖((x m).2 j).val‖<(m:ℝ)+1 := by
    rw [ae_all_iff]
    intro m
    exact (measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
      (PlanarPoissonWindow.ae_law_norm_lt_upper m)
  filter_upwards [hWithin,hUpper] with x hx hu
  intro i j h
  have hMono {a b : ℕ×ℕ} (hab : a.1<b.1) : ‖((x a.1).2 a.2).val‖<‖((x b.1).2 b.2).val‖ := by
    have hm : (a.1:ℝ)+1≤b.1 := by exact_mod_cast Nat.succ_le_iff.mpr hab
    exact (hu a.1 a.2).trans_le (hm.trans ((x b.1).2 b.2).property.1)
  have he : i.1=j.1 := by
    rcases lt_trichotomy i.1 j.1 with hij | he | hji
    · exact ((hMono (a:=i) (b:=j) hij).ne h).elim
    · exact he
    · exact ((hMono (a:=j) (b:=i) hji).ne h.symm).elim
  rcases i with ⟨m,i⟩
  rcases j with ⟨n,j⟩
  change m=n at he
  subst n
  exact Prod.ext rfl (hx m h)

end NHBandPoisson.PlanarPoissonSample

namespace NHBandPoisson.MarkedPoissonSample

theorem ae_distinct_label_norms :
    ∀ᵐ x ∂law,Injective (fun i : ℕ×ℕ ↦ ‖((x i.1).2 i.2).1.val‖) :=
  ae_of_ae_map measurable_forgetLocations.aemeasurable
    (map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_distinct_label_norms)

end NHBandPoisson.MarkedPoissonSample
