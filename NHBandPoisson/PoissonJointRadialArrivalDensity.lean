module

public import NHBandPoisson.PoissonOrderedDirections
public import NHBandPoisson.DiagonalDensity
public import NHBandPoisson.PeriodicCenteredEigenlineLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The first finitely many radial-area arrivals have the joint density
of ordered arrival times of a unit-rate Poisson process. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson.PlanarPoissonSample

def radialArrivalPrefix {k : ℕ} (x : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ i ∈ Finset.Iic j, x i

private def radialArrivalPrefixMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun j i ↦ if i ≤ j then 1 else 0

private theorem radialArrivalPrefixMatrix_mulVec (k : ℕ) (x : Fin k → ℝ) :
    radialArrivalPrefixMatrix k *ᵥ x = radialArrivalPrefix x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, radialArrivalPrefixMatrix, ite_mul, one_mul, zero_mul]
  rw [radialArrivalPrefix]
  have hI : Finset.Iic j = Finset.univ.filter (fun i ↦ i ≤ j) := by ext i; simp
  rw [hI, Finset.sum_filter]

theorem measurePreserving_radialArrivalPrefix (k : ℕ) :
    MeasurePreserving (radialArrivalPrefix (k := k)) volume volume := by
  let A := radialArrivalPrefixMatrix k
  let F := A.mulVecLin
  have hDet : LinearMap.det F = 1 := by
    change LinearMap.det (Matrix.toLin' A) = 1
    rw [LinearMap.det_toLin']
    have hTri : A.IsLowerTriangular := by
      intro j i hi
      change j < i at hi
      simp [A, radialArrivalPrefixMatrix, not_le.mpr hi]
    rw [Matrix.det_of_isLowerTriangular A hTri]
    simp [A, radialArrivalPrefixMatrix]
  have hF : (F : (Fin k → ℝ) → Fin k → ℝ) = radialArrivalPrefix :=
    funext (radialArrivalPrefixMatrix_mulVec k)
  rw [← hF]
  refine ⟨F.continuous_on_pi.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by simp [hDet]), hDet]
  simp

@[simp] theorem radialArrivalPrefix_zero {k : ℕ} (x : Fin (k + 1) → ℝ) :
    radialArrivalPrefix x 0 = x 0 := by
  have hI : Finset.Iic (0 : Fin (k + 1)) = {0} := Finset.Iic_bot
  simp only [radialArrivalPrefix, hI, Finset.sum_singleton]

@[simp] theorem radialArrivalPrefix_last {k : ℕ} (x : Fin (k + 1) → ℝ) :
    radialArrivalPrefix x (Fin.last k) = ∑ i, x i := by
  have hI : Finset.Iic (Fin.last k) = Finset.univ := by ext i; simp [Fin.le_last]
  simp only [radialArrivalPrefix, hI]

theorem radialArrivalPrefix_succ {k : ℕ} (x : Fin (k + 1) → ℝ) (i : Fin k) :
    radialArrivalPrefix x i.succ = radialArrivalPrefix x i.castSucc + x i.succ := by
  have hI : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert]
    rw [← Fin.val_inj]
    change j.val ≤ i.val + 1 ↔ j.val = i.val + 1 ∨ j.val ≤ i.val
    omega
  have hOut : i.succ ∉ Finset.Iic i.castSucc := by
    rw [Finset.mem_Iic]
    change ¬ i.val + 1 ≤ i.val
    omega
  simp only [radialArrivalPrefix, hI, Finset.sum_insert hOut, add_comm]

theorem radialArrivalPrefix_ordered_iff {k : ℕ} (x : Fin (k + 1) → ℝ) :
    (0 ≤ radialArrivalPrefix x 0 ∧ Monotone (radialArrivalPrefix x)) ↔ ∀ i, 0 ≤ x i := by
  constructor
  · rintro ⟨h₀, hM⟩ i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [radialArrivalPrefix_zero] using h₀
    · have h := hM (Fin.castSucc_le_succ (i := j))
      rw [radialArrivalPrefix_succ] at h
      linarith
  · intro hx
    refine ⟨by simpa only [radialArrivalPrefix_zero] using hx 0, ?_⟩
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦
      Finset.mem_Iic.mpr ((Finset.mem_Iic.mp ha).trans hij)) (fun a _ _ ↦ hx a)

def radialArrivalPrefixDensity {k : ℕ} (a : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
  if 0 ≤ a 0 ∧ Monotone a then ENNReal.ofReal (Real.exp (-a (Fin.last k))) else 0

theorem measurable_radialArrivalPrefixDensity (k : ℕ) : Measurable (radialArrivalPrefixDensity (k := k)) := by
  classical
  have hM : MeasurableSet {a : Fin (k + 1) → ℝ | Monotone a} := by
    change MeasurableSet {a : Fin (k + 1) → ℝ | ∀ i j, i ≤ j → a i ≤ a j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter hM)
    ((Real.continuous_exp.comp ((continuous_apply (Fin.last k)).neg)).measurable.ennreal_ofReal) measurable_const

theorem prod_exponentialPDF_eq_radialArrivalPrefixDensity {k : ℕ} (x : Fin (k + 1) → ℝ) :
    (∏ j, exponentialPDF 1 (x j)) = radialArrivalPrefixDensity (radialArrivalPrefix x) := by
  classical
  unfold radialArrivalPrefixDensity
  by_cases h : ∀ j, 0 ≤ x j
  · simp only [ite_eq_left ((radialArrivalPrefix_ordered_iff x).mpr h), radialArrivalPrefix_last]
    simp_rw [exponentialPDF_of_nonneg (h _), one_mul]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum, Finset.sum_neg_distrib]
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    have hBad : ¬ (0 ≤ radialArrivalPrefix x 0 ∧ Monotone (radialArrivalPrefix x)) :=
      fun h₀ ↦ hj.not_ge ((radialArrivalPrefix_ordered_iff x).mp h₀ j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (exponentialPDF_of_neg hj), ite_eq_right hBad]

theorem map_unitExponentials_radialArrivalPrefix (k : ℕ) :
    (Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1)).map radialArrivalPrefix =
      (volume : Measure (Fin (k + 1) → ℝ)).withDensity radialArrivalPrefixDensity := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := pi_eq_withDensity_prod (fun _ : Fin (k + 1) ↦ exponentialPDF 1)
    (fun _ ↦ (measurable_exponentialPDFReal 1).ennreal_ofReal)
  have hProd :
      Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1) =
        (volume : Measure (Fin (k + 1) → ℝ)).withDensity (fun x ↦ ∏ j, exponentialPDF 1 (x j)) := by
    exact h (fun _ ↦ inferInstanceAs (IsFiniteMeasure (expMeasure 1)))
  rw [hProd, show (fun x : Fin (k + 1) → ℝ ↦ ∏ j, exponentialPDF 1 (x j)) =
    radialArrivalPrefixDensity ∘ radialArrivalPrefix from funext prod_exponentialPDF_eq_radialArrivalPrefixDensity]
  exact map_withDensity_comp_of_measurePreserving (measurePreserving_radialArrivalPrefix (k + 1))
    (measurable_radialArrivalPrefixDensity k)

theorem radialArrivalPrefix_radialAreaGap (x : State) {k : ℕ} (i : Fin (k + 1)) :
    radialArrivalPrefix (fun j : Fin (k + 1) ↦ radialAreaGap x j.val) i = radialAreaArrival x i.val := by
  refine Fin.induction ?_ (fun j h ↦ ?_) i
  · simp [radialArrivalPrefix_zero, radialAreaGap, radialAreaDifferences]
  · rw [radialArrivalPrefix_succ, h]
    simp only [Fin.val_castSucc, Fin.val_succ, radialAreaGap, radialAreaDifferences,
      ite_eq_right (Nat.succ_ne_zero j.val), Nat.add_sub_cancel]
    ring

theorem map_law_radialAreaArrival_prefix (k : ℕ) :
    law.map (fun x (i : Fin (k + 1)) ↦ radialAreaArrival x i.val) =
      (volume : Measure (Fin (k + 1) → ℝ)).withDensity radialArrivalPrefixDensity := by
  let D (x : State) (i : Fin (k + 1)) := radialAreaGap x i.val
  have hD : Measurable D := measurable_pi_iff.mpr fun i ↦ measurable_radialAreaGap i.val
  have hA : Measurable (radialArrivalPrefix (k := k + 1)) := (measurePreserving_radialArrivalPrefix _).measurable
  have hComp : (fun x (i : Fin (k + 1)) ↦ radialAreaArrival x i.val) = radialArrivalPrefix ∘ D :=
    funext fun x ↦ funext fun i ↦ (radialArrivalPrefix_radialAreaGap x i).symm
  rw [hComp, ← Measure.map_map hA hD, show law.map D = _ from map_law_radialAreaGap_prefix (k + 1)]
  exact map_unitExponentials_radialArrivalPrefix k

theorem map_law_nearestDirections_radialAreaArrival_prefix (k : ℕ) :
    law.map (fun x ↦ ((fun i : Fin (k + 1) ↦ nearestDirections x i.val),
      fun i : Fin (k + 1) ↦ radialAreaArrival x i.val)) =
      (Measure.pi (fun _ : Fin (k + 1) ↦ uniformPlanarDirectionLaw)).prod
        ((volume : Measure (Fin (k + 1) → ℝ)).withDensity radialArrivalPrefixDensity) := by
  let I := Fin (k + 1)
  let A (x : ℕ → ℝ) := radialArrivalPrefix (fun j : I ↦ x j.val)
  let D (x : ℕ → PlanarDirection) (j : I) := x j.val
  let T (x : State) := (radialAreaGap x, nearestDirections x)
  let S : (ℕ → ℝ) × (ℕ → PlanarDirection) → (I → PlanarDirection) × (I → ℝ) :=
    Prod.map D A ∘ Prod.swap
  have hA : Measurable A := (measurePreserving_radialArrivalPrefix _).measurable.comp
    (measurable_pi_iff.mpr fun j : I ↦ measurable_pi_apply j.val)
  have hD : Measurable D := measurable_pi_iff.mpr fun j : I ↦ measurable_pi_apply j.val
  have hT : Measurable T := measurable_radialAreaGaps.prodMk measurable_nearestDirections
  have hS : Measurable S := (hD.prodMap hA).comp measurable_swap
  have hRead : (fun x ↦ ((fun i : I ↦ nearestDirections x i.val), fun i : I ↦ radialAreaArrival x i.val)) = S ∘ T := by
    funext x
    exact Prod.ext rfl (funext fun i ↦ (radialArrivalPrefix_radialAreaGap x i).symm)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hA' : (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map A =
      (volume : Measure (I → ℝ)).withDensity radialArrivalPrefixDensity := by
    let P (x : ℕ → ℝ) (j : I) := x j.val
    have hP : Measurable P := measurable_pi_iff.mpr fun j : I ↦ measurable_pi_apply j.val
    change (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map (radialArrivalPrefix ∘ P) = _
    rw [← Measure.map_map (measurePreserving_radialArrivalPrefix _).measurable hP,
      show (Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).map P = Measure.pi (fun _ : I ↦ expMeasure 1) by
        rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]]
    exact map_unitExponentials_radialArrivalPrefix k
  have hD' : (Measure.infinitePi (fun _ : ℕ ↦ uniformPlanarDirectionLaw)).map D =
      Measure.pi (fun _ : I ↦ uniformPlanarDirectionLaw) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [hRead, ← Measure.map_map hS hT, show law.map T = _ from map_law_radialAreaGaps_and_directions]
  unfold S
  rw [← Measure.map_map (hD.prodMap hA) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ hD hA, hD', hA']

end NHBandPoisson.PlanarPoissonSample
