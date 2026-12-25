module

public import NHBandPoisson.PoissonOrderedSpectralAtoms

/-! Distinctness of distances to a prescribed center follows from null
circles and the independence of the Poisson positions. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonWindow

theorem ae_positions_dist_ne (m : ℕ) (a : ℂ) (r : ℝ) :
    ∀ᵐ p ∂positions m, dist p.val a ≠ r := by
  have hNull : (volume : Measure ℂ) (sphere a r) = 0 := Measure.addHaar_sphere volume a r
  simpa only [mem_sphere] using ae_positions_avoid_null m isClosed_sphere.measurableSet hNull

theorem ae_law_position_dist_ne (m j : ℕ) (a : ℂ) (r : ℝ) :
    ∀ᵐ p ∂law m, dist (p.2 j).val a ≠ r :=
  Measure.quasiMeasurePreserving_snd.ae
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ positions m) j).quasiMeasurePreserving.ae
      (ae_positions_dist_ne m a r))

theorem ae_law_distinct_distances (m : ℕ) (a : ℂ) :
    ∀ᵐ p ∂law m, Injective (fun j : ℕ ↦ dist (p.2 j).val a) := by
  let ν := positions m
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let D := {p : support m × support m | dist p.1.val a = dist p.2.val a}
  have hRad : Measurable (fun p : support m ↦ dist p.val a) :=
    (continuous_subtype_val.dist continuous_const).measurable
  have hD : MeasurableSet D := measurableSet_eq_fun (hRad.comp measurable_fst) (hRad.comp measurable_snd)
  have hNull : (ν.prod ν) D = 0 := by
    rw [Measure.prod_apply hD]
    have hZero (p : support m) : ν (Prod.mk p ⁻¹' D) = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        ((ae_positions_dist_ne m a (dist p.val a)).mono fun q hq he ↦ hq he.symm)
    simp_rw [hZero, lintegral_zero]
  have hOutside : ∀ᵐ p ∂ν.prod ν, p ∉ D := measure_eq_zero_iff_ae_notMem.mp hNull
  have hArray : ∀ᵐ u ∂μ, Injective (fun j : ℕ ↦ dist (u j).val a) := by
    change ∀ᵐ u ∂μ, ∀ i j, dist (u i).val a = dist (u j).val a → i = j
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : i = j
    · exact ae_of_all _ fun _ _ ↦ h
    · have he : μ.map (fun u ↦ (u i, u j)) = ν.prod ν :=
        Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) h
      exact (ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        (he.symm ▸ hOutside)).mono (fun _ hu hEq ↦ (hu hEq).elim)
  exact Measure.quasiMeasurePreserving_snd.ae hArray

end NHBandPoisson.PlanarPoissonWindow

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_distinct_label_distances (a : ℂ) :
    ∀ᵐ x ∂law, Injective (fun i : ℕ × ℕ ↦ dist (labelSpectralPoint x i) a) := by
  change ∀ᵐ x ∂law, ∀ i j : ℕ × ℕ, dist (labelSpectralPoint x i) a = dist (labelSpectralPoint x j) a → i = j
  rw [ae_all_iff]
  rintro ⟨m, i⟩
  rw [ae_all_iff]
  rintro ⟨n, j⟩
  by_cases he : m = n
  · subst n
    exact ((measurePreserving_eval_infinitePi PlanarPoissonWindow.law m).quasiMeasurePreserving.ae
      (PlanarPoissonWindow.ae_law_distinct_distances m a)).mono fun _ hx h ↦ Prod.ext rfl (hx h)
  · let T (p : PlanarPoissonWindow.State m × PlanarPoissonWindow.State n) :=
      dist (p.1.2 i).val a
    let U (p : PlanarPoissonWindow.State m × PlanarPoissonWindow.State n) :=
      dist (p.2.2 j).val a
    let D := {p | T p = U p}
    have hM k l : Measurable (fun p : PlanarPoissonWindow.State k ↦ dist (p.2 l).val a) :=
      ((continuous_subtype_val.dist continuous_const).measurable).comp
        ((measurable_pi_apply l).comp measurable_snd)
    have hD : MeasurableSet D := measurableSet_eq_fun ((hM m i).comp measurable_fst) ((hM n j).comp measurable_snd)
    have hNull : ((PlanarPoissonWindow.law m).prod (PlanarPoissonWindow.law n)) D = 0 := by
      rw [Measure.prod_apply hD]
      have hZero (p : PlanarPoissonWindow.State m) : PlanarPoissonWindow.law n (Prod.mk p ⁻¹' D) = 0 :=
        measure_eq_zero_iff_ae_notMem.mpr
          ((PlanarPoissonWindow.ae_law_position_dist_ne n j a (dist (p.2 i).val a)).mono
            fun _ hx heq ↦ hx heq.symm)
      simp_rw [hZero, lintegral_zero]
    have hProd : law.map (fun x ↦ (x m, x n)) = (PlanarPoissonWindow.law m).prod (PlanarPoissonWindow.law n) :=
      Measure.infinitePi_map_eval_prod (P := PlanarPoissonWindow.law) he
    have hOutside : ∀ᵐ p ∂law.map (fun x ↦ (x m, x n)), p ∉ D :=
      hProd.symm ▸ measure_eq_zero_iff_ae_notMem.mp hNull
    exact (ae_of_ae_map ((measurable_pi_apply m).prodMk (measurable_pi_apply n)).aemeasurable
      hOutside).mono (fun _ hx h ↦ (hx h).elim)

theorem ae_distinct_radialSpectralPoint_distances (a : ℂ) :
    ∀ᵐ x ∂law, Injective (fun j ↦ dist (radialSpectralPoint x j) a) := by
  filter_upwards [ae_radialLabel_injective, ae_distinct_label_distances a] with x hI hD
  exact hD.comp hI

theorem tendsto_radialSpectralPoint_norm_atTop (x : State)
    (hOrder : StrictMono (fun j ↦ ‖radialSpectralPoint x j‖))
    (hAtoms : atoms x = Measure.sum (fun j ↦ Measure.dirac (radialSpectralPoint x j))) :
    Tendsto (fun j ↦ ‖radialSpectralPoint x j‖) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro r
  obtain ⟨k, hk⟩ := exists_nat_atoms_apply_of_bounded x (B := ball (0 : ℂ) r) measurableSet_ball isBounded_ball
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (le_radialSpectralPoint_norm_iff_atoms_ball_le x hOrder hAtoms j r).mpr (hk ▸ by exact_mod_cast hj)

theorem ae_tendsto_radialSpectralPoint_dist_atTop (a : ℂ) :
    ∀ᵐ x ∂law, Tendsto (fun j ↦ dist (radialSpectralPoint x j) a) atTop atTop := by
  filter_upwards [ae_radialLabel_strictMono_and_range, ae_atoms_eq_sum_radialSpectralPoint] with x hOrder hAtoms
  apply Filter.tendsto_atTop.mpr
  intro r
  filter_upwards [(Filter.tendsto_atTop.mp (tendsto_radialSpectralPoint_norm_atTop x hOrder.1 hAtoms)) (r + ‖a‖)] with j hj
  rw [dist_eq_norm]
  have h := norm_le_norm_sub_add (radialSpectralPoint x j) a
  linarith

end NHBandPoisson.PlanarPoissonSample
