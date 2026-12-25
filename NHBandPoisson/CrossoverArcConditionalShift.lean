module

public import NHBandPoisson.CrossoverArcGaussianShift
public import NHBandPoisson.CrossoverArcWindowMeasurability
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform disk shifts of the finite pencil give the conditional
intensity used in the independent-arc Poisson comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal NNReal Classical

namespace NHBandPoisson

def crossoverArcUniformDiskShift (r : ℝ) : Measure ℂ :=
  ENNReal.ofReal ((Real.pi*r^2)⁻¹) • (volume : Measure ℂ).restrict (closedBall 0 r)

private theorem volume_crossoverArcDisk (a : ℂ) {r : ℝ} (hr : 0≤r) :
    (volume : Measure ℂ) (closedBall a r)=ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_closedBall,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi,← ENNReal.ofReal_mul (sq_nonneg r),mul_comm]

theorem isProbabilityMeasure_crossoverArcUniformDiskShift {r : ℝ} (hr : 0<r) :
    IsProbabilityMeasure (crossoverArcUniformDiskShift r) := by
  constructor
  rw [crossoverArcUniformDiskShift,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    volume_crossoverArcDisk _ hr.le,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

theorem map_crossoverArcUniformDiskShift_add (r : ℝ) (x : ℂ) :
    (crossoverArcUniformDiskShift r).map (fun z ↦ x+z)=
      ENNReal.ofReal ((Real.pi*r^2)⁻¹) • (volume : Measure ℂ).restrict (closedBall x r) := by
  let e := MeasurableEquiv.addLeft x
  have he : MeasurePreserving e (volume : Measure ℂ) volume := measurePreserving_add_left volume x
  have hpre : e ⁻¹' closedBall x r=closedBall 0 r := by
    ext z
    change dist (x+z) x≤r ↔ dist z 0≤r
    simp [dist_eq_norm]
  change (crossoverArcUniformDiskShift r).map e=_
  rw [crossoverArcUniformDiskShift,Measure.map_smul _ e.measurable.aemeasurable,
    ← hpre,← e.restrict_map,he.map_eq]

def crossoverArcShiftedFiniteRootDensity (r : ℝ) (Z : Finset ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi*r^2)⁻¹)*
    ∑ x∈Z,(closedBall x r).indicator (fun _ ↦ (1:ℝ≥0∞)) z

theorem crossoverArcShiftedFiniteRootDensity_eq_diskCount (r : ℝ) (Z : Finset ℂ) (z : ℂ) :
    crossoverArcShiftedFiniteRootDensity r Z z=
      ENNReal.ofReal ((Real.pi*r^2)⁻¹)*((Z.filter (fun x ↦ x∈closedBall z r)).card:ℝ≥0∞) := by
  classical
  unfold crossoverArcShiftedFiniteRootDensity
  congr 1
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.indicator,mem_closedBall,dist_comm]

theorem lintegral_crossoverArc_shiftedFiniteRootSum (r : ℝ) (Z : Finset ℂ)
    (f : ℂ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t,∑ x∈Z,f (x+t) ∂crossoverArcUniformDiskShift r)=
      ∫⁻ z,f z*crossoverArcShiftedFiniteRootDensity r Z z := by
  classical
  let c := ENNReal.ofReal ((Real.pi*r^2)⁻¹)
  have hAdd (x : ℂ) : Measurable (fun t : ℂ ↦ x+t) := (continuous_const.add continuous_id).measurable
  have hShift (x : ℂ) : (∫⁻ t,f (x+t) ∂crossoverArcUniformDiskShift r)=
      c * ∫⁻ z in closedBall x r,f z := by
    rw [← lintegral_map hf (hAdd x),
      map_crossoverArcUniformDiskShift_add,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_finsetSum (f:=fun x t ↦ f (x+t)) Z (fun x _ ↦ hf.comp (hAdd x))]
  simp_rw [hShift,← Finset.mul_sum]
  simp_rw [← lintegral_indicator measurableSet_closedBall]
  rw [← lintegral_finsetSum (f:=fun x ↦ (closedBall x r).indicator f) Z
    (fun x _ ↦ hf.indicator measurableSet_closedBall),
    ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  unfold crossoverArcShiftedFiniteRootDensity
  change c*(∑ x∈Z,(closedBall x r).indicator f z)=
    f z*(c*∑ x∈Z,(closedBall x r).indicator (fun _ ↦ (1:ℝ≥0∞)) z)
  rw [mul_left_comm (f z) c]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : z∈closedBall x r <;> simp [hx]

theorem ae_norm_le_crossoverArcUniformDiskShift (r : ℝ) :
    ∀ᵐ t ∂crossoverArcUniformDiskShift r, ‖t‖≤r := by
  have h : ∀ᵐ t ∂crossoverArcUniformDiskShift r, t∈closedBall 0 r := by
    refine ae_iff.mpr ?_
    have hNull := ae_iff.mp (ae_restrict_mem (μ:=(volume : Measure ℂ))
      (measurableSet_closedBall (x:=(0:ℂ)) (ε:=r)))
    rw [crossoverArcUniformDiskShift,Measure.smul_apply,hNull,smul_zero]
  simpa only [mem_closedBall,dist_zero_right] using h

theorem crossoverRingArcPencilPolynomial_shiftProfile {W L : ℕ}
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L→ℂ) (ε t : ℂ) :
    crossoverRingArcPencilPolynomial A (crossoverArcAddGaussianShift A (ε*t,X)) a ε=
      crossoverRingArcPencilPolynomial A X (fun i ↦ a i-(if i∈A then t else 0)) ε := by
  apply Polynomial.funext
  intro z
  rw [eval_crossoverRingArcPencilPolynomial,eval_crossoverRingArcPencilPolynomial]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hi : i.1∈A <;>
      simp [crossoverArcAddGaussianShift,crossoverRingArcProjection,Matrix.sub_apply,hi] <;> ring
  · simp [crossoverArcAddGaussianShift,crossoverRingArcProjection,Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ h]

theorem crossoverArcWindowEquationCount_shiftProfile {W L : ℕ}
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L→ℂ) (ε t : ℂ) (D : Set ℂ) :
    crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*t,X)) a ε D=
      crossoverArcWindowEquationCount A X (fun i ↦ a i-(if i∈A then t else 0)) ε D := by
  unfold crossoverArcWindowEquationCount
  rw [crossoverRingArcPencilPolynomial_shiftProfile]

theorem crossoverArcWindowEquationCount_shifted_eq_sum {W L : ℕ}
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L→ℂ) {ε : ℂ} (hε : ε≠0)
    (hp : crossoverRingArcPencilPolynomial A X a ε≠0) (D : Set ℂ) (t : ℂ) :
    (crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*t,X)) a ε D:ℝ≥0∞)=
      ∑ x∈(crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,
        D.indicator (fun _ ↦ (1:ℝ≥0∞)) (x+t) := by
  classical
  let p := crossoverRingArcPencilPolynomial A X a ε
  have hP : crossoverRingArcPencilPolynomial A (crossoverArcAddGaussianShift A (ε*t,X)) a ε≠0 := by
    rw [crossoverRingArcPencilPolynomial_translate_shift A X a hε]
    exact Polynomial.comp_X_add_C_ne_zero_iff.mpr hp
  have hScale : ε*t/ε=t := by rw [mul_comm ε,mul_div_cancel_right₀ _ hε]
  rw [crossoverArcWindowEquationCount_eq_windowRoots_card _ _ _ _ _ hP]
  unfold crossoverArcWindowRoots
  rw [crossoverRingArcPencilPolynomial_roots_translate_shift A X a hε,hScale,Multiset.toFinset_map]
  let e := (Equiv.addRight t).toEmbedding
  change (((p.roots.toFinset.image e).filter (·∈D)).card:ℝ≥0∞)=_
  rw [← Finset.map_eq_image,Finset.filter_map,Finset.card_map,Finset.natCast_card_filter]
  rfl

theorem lintegral_crossoverArcWindowEquationCount_diskShift {W L : ℕ}
    (A : Finset (Fin L)) (X : BandMatrix W L) (a : Fin L→ℂ) {ε : ℂ} (hε : ε≠0)
    (hp : crossoverRingArcPencilPolynomial A X a ε≠0) (r : ℝ)
    {D : Set ℂ} (hD : MeasurableSet D) :
    (∫⁻ t,(crossoverArcWindowEquationCount A (crossoverArcAddGaussianShift A (ε*t,X)) a ε D:ℝ≥0∞)
      ∂crossoverArcUniformDiskShift r)=
        ∫⁻ z in D,crossoverArcShiftedFiniteRootDensity r
          (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset z := by
  simp_rw [crossoverArcWindowEquationCount_shifted_eq_sum A X a hε hp D]
  rw [lintegral_crossoverArc_shiftedFiniteRootSum _ _ _ (measurable_const.indicator hD),
    ← lintegral_indicator hD]
  apply lintegral_congr
  intro z
  by_cases hz : z∈D <;> simp [hz]

theorem map_crossoverArcWindowEquationCounts_independent_diskShifts
    {J : Type*} [Fintype J] {W L : ℕ} (A : J→Finset (Fin L)) (X : BandMatrix W L)
    (a : J→Fin L→ℂ) (ε : ℂ) {r : ℝ} (hr : 0<r) {D : Set ℂ} (hD : IsCompact D) :
    let μ := crossoverArcUniformDiskShift r
    let C j (t : ℂ) := crossoverArcWindowEquationCount (A j)
      (crossoverArcAddGaussianShift (A j) (ε*t,X)) (a j) ε D
    (Measure.pi (fun _ : J ↦ μ)).map (fun t j ↦ C j (t j))=
      Measure.pi (fun j ↦ μ.map (C j)) := by
  intro μ C
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_crossoverArcUniformDiskShift hr
  have hC (j : J) : Measurable (C j) :=
    (measurable_crossoverArcWindowEquationCount (A j) (a j) ε hD).comp
      ((continuous_crossoverArcAddGaussianShift (A j)).measurable.comp
        ((continuous_const.mul continuous_id).measurable.prodMk measurable_const))
  exact Measure.pi_map_pi (fun j ↦ (hC j).aemeasurable)

end NHBandPoisson
