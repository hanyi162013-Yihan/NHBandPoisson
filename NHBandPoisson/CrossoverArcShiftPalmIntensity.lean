module

public import NHBandPoisson.CrossoverArcShiftPalmSupport

/-! Every nonempty arc has positive finite intensity at every pin,
so the explicit Palm measure can be normalized to a probability. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}

theorem ae_crossoverArcCenteredMatrixLaw_has_simpleRoot (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) :
    ∀ᵐ A ∂crossoverArcCenteredMatrixLaw W arc,
      (crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε)).Nonempty := by
  classical
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let R (A : BandMatrix W l) := crossoverArcSimpleRoots (p A)
  let m (A : BandMatrix W l) := ∑' _r : R A,(1:ℝ≥0∞)
  let hBorel : BorelSpace (BandMatrix W l) := inferInstanceAs (BorelSpace (Site W l→Site W l→ℂ))
  have hm : Measurable m := @measurable_crossoverArcSimpleRootSum (BandMatrix W l) _ _ _ _ _ _ hBorel p
    (analyticAt_eval_crossoverRingArcPencil_joint arc a ε) (fun _ ↦ 1) measurable_const
  have he (A : BandMatrix W l) : (R A).Nonempty ↔ 0<m A := by
    constructor
    · rintro ⟨r,hr⟩
      exact zero_lt_one.trans_le (ENNReal.le_tsum (f:=fun _ : R A ↦ (1:ℝ≥0∞)) ⟨r,hr⟩)
    · intro h
      by_contra hn
      let : IsEmpty (R A) := ⟨fun r ↦ hn ⟨r,r.property⟩⟩
      change 0<(∑' _r : R A,(1:ℝ≥0∞)) at h
      rw [tsum_empty] at h
      exact lt_irrefl _ h
  have hM : MeasurableSet {A : BandMatrix W l | (R A).Nonempty} := by
    simp_rw [he]
    exact measurableSet_lt measurable_const hm
  let S := arc.product (Finset.univ : Finset (Fin W))
  have hOriginal : ∀ᵐ A ∂matrixLaw W l,(R A).Nonempty := by
    have h := ae_crossoverWeightedPencilPolynomial_degree_separable hW S
      (fun i ↦ -ε*a i.1) (fun _ ↦ -ε) (fun _ _ ↦ neg_ne_zero.mpr hε)
    filter_upwards [h] with A hA
    have hSep : (p A).Separable := hA.2
    have hD : (p A).natDegree=S.card := hA.1
    have hPos : 0<(p A).roots.card := by
      rw [← (IsAlgClosed.splits (p A)).natDegree_eq_card_roots,hD]
      simpa [S] using Nat.mul_pos hArc.card_pos hW
    obtain ⟨r,hr⟩ := Multiset.card_pos_iff_exists_mem.mp hPos
    have hRoot := (Polynomial.mem_roots hSep.ne_zero).mp hr
    exact ⟨r,hRoot,eval_derivative_ne_zero_of_root_separable hSep hRoot⟩
  rw [matrixLaw_eq_map_independent_crossoverArcShift arc hW hArc] at hOriginal
  have hProd := (ae_map_iff (continuous_crossoverArcAddGaussianShift arc).measurable.aemeasurable hM).mp hOriginal
  obtain ⟨s,hs⟩ := (Measure.ae_ae_of_ae_prod hProd).exists
  filter_upwards [hs] with A hA
  have hTrans := crossoverRingArcPencilPolynomial_translate_shift arc A a hε s
  change (crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc
    (crossoverArcAddGaussianShift arc (s,A)) a ε)).Nonempty at hA
  rw [hTrans,neg_div] at hA
  obtain ⟨r,hr⟩ := hA
  let e := crossoverArcSimpleRootShiftEquiv (p A) (s/ε)
  exact ⟨(e.symm ⟨r,hr⟩:ℂ),(e.symm ⟨r,hr⟩).property⟩

theorem crossoverRingArcShiftPalmMeasure_univ_pos (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (u : ℂ) :
    0<crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u univ := by
  let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
  let ν := crossoverArcCenteredMatrixLaw W arc
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let m (A : BandMatrix W l) := ∑' r : crossoverArcSimpleRoots (p A),circularGaussianDensity σ (u-r)
  have hσ : 0<σ := mul_pos (crossoverArcGaussianShiftVariance_pos arc hW hArc)
    (pow_pos (nnnorm_pos.mpr (inv_ne_zero hε)) _)
  have hDensity (r : ℂ) : 0<circularGaussianDensity σ (u-r) := by
    rw [circularGaussianDensity_eq_radial hσ]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hPos : ∀ᵐ A ∂ν,0<m A := (ae_crossoverArcCenteredMatrixLaw_has_simpleRoot hW arc hArc a hε).mono (by
    rintro A ⟨r,hr⟩
    exact (hDensity r).trans_le (ENNReal.le_tsum
      (f:=fun z : crossoverArcSimpleRoots (p A) ↦ circularGaussianDensity σ (u-z)) ⟨r,hr⟩))
  let hBorel : BorelSpace (BandMatrix W l) := inferInstanceAs (BorelSpace (Site W l→Site W l→ℂ))
  have hm : Measurable m := @measurable_crossoverArcSimpleRootSum (BandMatrix W l) _ _ _ _ _ _ hBorel p
    (analyticAt_eval_crossoverRingArcPencil_joint arc a ε)
    (fun z ↦ circularGaussianDensity σ (u-z.1))
    ((measurable_circularGaussianDensity σ).comp (measurable_const.sub measurable_fst))
  have hInt : 0<∫⁻ A,m A ∂ν := by
    by_contra! h
    have hZ := (lintegral_eq_zero_iff' hm.aemeasurable).mp (nonpos_iff_eq_zero.mp h)
    obtain ⟨A,h₁,h₂⟩ := (hPos.and hZ).exists
    exact h₁.ne' h₂
  calc
    0 < ∫⁻ A,m A ∂ν := hInt
    _ = ∫⁻ _A,1 ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u := by
      rw [lintegral_crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u _ measurable_const]
      simp only [m,ν,σ,p,mul_one]
    _ = _ := by simp

def crossoverRingArcShiftPalmProbability (arc : Finset (Fin l)) (a : Fin l→ℂ)
    (ε u : ℂ) : Measure (BandMatrix W l) :=
  let ν := crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u
  (ν univ)⁻¹ • ν

theorem isProbabilityMeasure_crossoverRingArcShiftPalmProbability (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (u : ℂ) :
    IsProbabilityMeasure (crossoverRingArcShiftPalmProbability (W:=W) arc a ε u) := by
  have hPos := crossoverRingArcShiftPalmMeasure_univ_pos hW arc hArc a hε u
  have hFin := (crossoverRingArcShiftPalmMeasure_univ_le hW arc hArc a hε u).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top W)
      (ENNReal.natCast_lt_top arc.card)) ENNReal.ofReal_lt_top)
  refine ⟨?_⟩
  simp only [crossoverRingArcShiftPalmProbability,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hPos.ne' hFin.ne

end NHBandPoisson
