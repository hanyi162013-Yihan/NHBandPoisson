module

public import NHBandPoisson.PeriodicRadialAnchorDirectionWeakLimit
public import NHBandPoisson.SphericalShareParticipationConcentration
public import Mathlib.Probability.StrongLaw

/-! At growing width, any fixed number of the normalized coordinate
shares, multiplied by the width, converge to independent unit exponentials. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def unitExpInfiniteLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

instance : IsProbabilityMeasure unitExpInfiniteLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1))

def unitExpPrefix (W : ℕ) (x : ℕ → ℝ) (i : Fin W) : ℝ := x i.val

theorem measurable_unitExpPrefix (W : ℕ) : Measurable (unitExpPrefix W) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

theorem map_unitExpInfiniteLaw_prefix (W : ℕ) :
    unitExpInfiniteLaw.map (unitExpPrefix W) = unitExpSample W := by
  change (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (fun x (i : Fin W) ↦ x i.val) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi, unitExpSample]

theorem ae_tendsto_unitExpPrefix_average :
    ∀ᵐ x ∂unitExpInfiniteLaw, Tendsto (fun W ↦ powerAverage 1 (unitExpPrefix W x)) atTop (𝓝 1) := by
  let X (i : ℕ) (x : ℕ → ℝ) := x i
  have hMP (i : ℕ) : MeasurePreserving (X i) unitExpInfiniteLaw (expMeasure 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i
  have hInt : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa only [pow_one] using integrable_unitExp_pow 1
  have hMean : (∫ x : ℝ, x ∂expMeasure 1) = 1 := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one] using integral_unitExp_pow 1
  have hZero : (∫ x, X 0 x ∂unitExpInfiniteLaw) = 1 := by
    rw [← (hMP 0).map_eq] at hMean
    have hF : AEStronglyMeasurable (fun x : ℝ ↦ x) (unitExpInfiniteLaw.map (X 0)) :=
      measurable_id.aestronglyMeasurable
    rw [integral_map (hMP 0).measurable.aemeasurable hF] at hMean
    exact hMean
  have hI : iIndepFun X unitExpInfiniteLaw := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have h := strong_law_ae_real X ((hMP 0).integrable_comp_of_integrable hInt)
    (fun _ _ hne ↦ hI.indepFun hne)
    (fun i ↦ ⟨(hMP i).measurable.aemeasurable, (hMP 0).measurable.aemeasurable,
      (hMP i).map_eq.trans (hMP 0).map_eq.symm⟩)
  rw [hZero] at h
  refine h.mono fun x hx ↦ hx.congr' (Eventually.of_forall fun W ↦ ?_)
  simp only [powerAverage, pow_one, unitExpPrefix, X]
  rw [Fin.sum_univ_eq_sum_range]

def unitExpInfiniteFamilyLaw (k : ℕ) : Measure (Fin k → ℕ → ℝ) :=
  Measure.pi fun _ ↦ unitExpInfiniteLaw

instance (k : ℕ) : IsProbabilityMeasure (unitExpInfiniteFamilyLaw k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin k ↦ unitExpInfiniteLaw))

def unitExpLeadingFamily (k m : ℕ) (x : Fin k → ℕ → ℝ) (i : Fin k) (j : Fin m) :=
  x i j.val

theorem measurable_unitExpLeadingFamily (k m : ℕ) : Measurable (unitExpLeadingFamily k m) :=
  Measurable.of_eval fun i ↦ (measurable_unitExpPrefix m).comp (measurable_pi_apply i)

def independentUnitExpFamilyLaw (k m : ℕ) : ProbabilityMeasure (Fin k → Fin m → ℝ) :=
  ⟨Measure.pi (fun _ : Fin k ↦ unitExpSample m), inferInstance⟩

theorem map_unitExpInfiniteFamilyLaw_leading (k m : ℕ) :
    (unitExpInfiniteFamilyLaw k).map (unitExpLeadingFamily k m) =
      (independentUnitExpFamilyLaw k m : Measure (Fin k → Fin m → ℝ)) := by
  change (Measure.pi (fun _ : Fin k ↦ unitExpInfiniteLaw)).map (fun x i ↦ unitExpPrefix m (x i)) =
    Measure.pi (fun _ : Fin k ↦ unitExpSample m)
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_unitExpPrefix m).aemeasurable)]
  simp_rw [map_unitExpInfiniteLaw_prefix]

def sphericalFamilyFromUnitExp (W k : ℕ) (x : Fin k → ℕ → ℝ) (i : Fin k) : Fin W → ℝ :=
  normalizeCoordinateWeights (unitExpPrefix W (x i))

theorem measurable_sphericalFamilyFromUnitExp (W k : ℕ) : Measurable (sphericalFamilyFromUnitExp W k) :=
  Measurable.of_eval fun i ↦ (measurable_normalizeCoordinateWeights W).comp
    ((measurable_unitExpPrefix W).comp (measurable_pi_apply i))

theorem map_unitExpInfiniteFamilyLaw_spherical (W k : ℕ) :
    (unitExpInfiniteFamilyLaw k).map (sphericalFamilyFromUnitExp W k) = sphericalFamilyCoordinateShareLaw W k := by
  let F := normalizeCoordinateWeights (W := W) ∘ unitExpPrefix W
  have hF : Measurable F := (measurable_normalizeCoordinateWeights W).comp (measurable_unitExpPrefix W)
  change (Measure.pi (fun _ : Fin k ↦ unitExpInfiniteLaw)).map (fun x i ↦ F (x i)) =
    Measure.pi (fun _ : Fin k ↦ sphericalCoordinateShareLaw W)
  rw [Measure.pi_map_pi (fun _ ↦ hF.aemeasurable)]
  have hMap : unitExpInfiniteLaw.map F = sphericalCoordinateShareLaw W := by
    change unitExpInfiniteLaw.map (normalizeCoordinateWeights ∘ unitExpPrefix W) = _
    rw [← Measure.map_map (measurable_normalizeCoordinateWeights W) (measurable_unitExpPrefix W),
      map_unitExpInfiniteLaw_prefix, sphericalCoordinateShareLaw_eq_map_unitExpSample]
  simp_rw [hMap]

def scaledLeadingCoordinateShares (W k m : ℕ) (x : Fin k → Fin W → ℝ) (i : Fin k) (j : Fin m) : ℝ :=
  if hj : j.val < W then (W : ℝ) * x i ⟨j.val, hj⟩ else 0

theorem measurable_scaledLeadingCoordinateShares (W k m : ℕ) :
    Measurable (scaledLeadingCoordinateShares W k m) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hj : j.val < W
  · rw [show (fun x ↦ scaledLeadingCoordinateShares W k m x i j) =
        (fun x ↦ (W : ℝ) * x i ⟨j.val, hj⟩) from funext fun _ ↦ dite_eq_left hj]
    have hU : Measurable (fun x : Fin k → Fin W → ℝ ↦ x i) := measurable_pi_apply i
    have hRead : Measurable (fun x : Fin k → Fin W → ℝ ↦ x i ⟨j.val, hj⟩) :=
      (measurable_pi_apply (⟨j.val, hj⟩ : Fin W)).comp hU
    exact hRead.const_mul _
  · rw [show (fun x ↦ scaledLeadingCoordinateShares W k m x i j) = fun _ ↦ 0 from
      funext fun _ ↦ dite_eq_right hj]
    exact measurable_const

theorem ae_tendsto_scaledLeadingCoordinateShares (W : ℕ → ℕ) (hW : Tendsto W atTop atTop) (k m : ℕ) :
    ∀ᵐ x ∂unitExpInfiniteFamilyLaw k,
      Tendsto (fun n ↦ scaledLeadingCoordinateShares (W n) k m (sphericalFamilyFromUnitExp (W n) k x))
        atTop (𝓝 (unitExpLeadingFamily k m x)) := by
  have hAll : ∀ᵐ x ∂unitExpInfiniteFamilyLaw k, ∀ i : Fin k,
      Tendsto (fun n ↦ powerAverage 1 (unitExpPrefix n (x i))) atTop (𝓝 1) :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin k ↦ unitExpInfiniteLaw) i).quasiMeasurePreserving.ae
      ae_tendsto_unitExpPrefix_average
  filter_upwards [hAll] with x hx
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (tendsto_const_nhds (x := x i j.val)).div ((hx i).comp hW) (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hW.eventually_ge_atTop m] with n hn
  have hj : j.val < W n := j.isLt.trans_le hn
  change x i j.val / powerAverage 1 (unitExpPrefix (W n) (x i)) =
    scaledLeadingCoordinateShares (W n) k m (sphericalFamilyFromUnitExp (W n) k x) i j
  rw [scaledLeadingCoordinateShares, dite_eq_left hj]
  simp only [powerAverage, normalizeCoordinateWeights, sphericalFamilyFromUnitExp, unitExpPrefix, pow_one]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

theorem tendsto_sphericalFamilyScaledLeadingCoordinateShareLaw (W : ℕ → ℕ)
    (hW : Tendsto W atTop atTop) (k m : ℕ) :
    Tendsto (fun n ↦ observationLaw (sphericalFamilyCoordinateShareLaw (W n) k)
      (measurable_scaledLeadingCoordinateShares (W n) k m)) atTop (𝓝 (independentUnitExpFamilyLaw k m)) := by
  let μ := unitExpInfiniteFamilyLaw k
  let F n := sphericalFamilyFromUnitExp (W n) k
  let D n := scaledLeadingCoordinateShares (W n) k m
  let G := unitExpLeadingFamily k m
  have hF n : Measurable (F n) := measurable_sphericalFamilyFromUnitExp (W n) k
  have hD n : Measurable (D n) := measurable_scaledLeadingCoordinateShares (W n) k m
  have hG : Measurable G := measurable_unitExpLeadingFamily k m
  have h := tendsto_observationLaw_of_ae_tendsto μ (fun n ↦ (hD n).comp (hF n)) hG
    (ae_tendsto_scaledLeadingCoordinateShares W hW k m)
  have hFin n : observationLaw μ ((hD n).comp (hF n)) =
      observationLaw (sphericalFamilyCoordinateShareLaw (W n) k) (hD n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (D n ∘ F n) = (sphericalFamilyCoordinateShareLaw (W n) k).map (D n)
    rw [← Measure.map_map (hD n) (hF n), show μ.map (F n) = sphericalFamilyCoordinateShareLaw (W n) k from
      map_unitExpInfiniteFamilyLaw_spherical (W n) k]
  have hLim : observationLaw μ hG = independentUnitExpFamilyLaw k m :=
    ProbabilityMeasure.toMeasure_injective (map_unitExpInfiniteFamilyLaw_leading k m)
  simpa only [hFin, hLim] using h

end NHBandPoisson
