module

public import NHBandPoisson.CrossoverArcShiftPalmMeasure

/-! The arc-pencil Palm measure is finite and is supported on matrices
whose pencil has a simple root at the specified spectral parameter. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W l : ℕ}

theorem continuous_eval_derivative_crossoverRingArcPencil (arc : Finset (Fin l))
    (a : Fin l→ℂ) (ε : ℂ) :
    Continuous (fun z : ℂ × BandMatrix W l ↦ (crossoverRingArcPencilPolynomial arc z.2 a ε).derivative.eval z.1) := by
  unfold crossoverRingArcPencilPolynomial crossoverArcPencilPolynomial
  simp_rw [crossoverWeightedPencilPolynomial_eq_sum_principal,Polynomial.derivative_sum,
    Polynomial.eval_finsetSum,Polynomial.derivative_C_mul_X_pow,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply continuous_finsetSum
  intro s _
  have hM : Continuous (fun z : ℂ × BandMatrix W l ↦
      z.2+Matrix.diagonal (fun i : Site W l ↦ -ε*a i.1)) := continuous_snd.add continuous_const
  have hd := (hM.matrix_submatrix (Subtype.val : (sᶜ : Finset (Site W l)) → Site W l)
    Subtype.val).matrix_det
  exact ((continuous_const.mul hd).mul continuous_const).mul (continuous_fst.pow _)

theorem ae_crossoverRingArcShiftPalmMeasure_simpleRoot (arc : Finset (Fin l))
    (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (u : ℂ) :
    ∀ᵐ A ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u,
      u∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε) := by
  let p (A : BandMatrix W l) := crossoverRingArcPencilPolynomial arc A a ε
  let S := {A : BandMatrix W l | u∉crossoverArcSimpleRoots (p A)}
  have hE : Measurable (fun A : BandMatrix W l ↦ (p A).eval u) :=
    ((continuous_eval_crossoverRingArcPencil arc a ε).comp (continuous_id.prodMk continuous_const)).measurable
  have hD : Measurable (fun A : BandMatrix W l ↦ (p A).derivative.eval u) :=
    ((continuous_eval_derivative_crossoverRingArcPencil arc a ε).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hS : MeasurableSet S := ((measurableSet_eq_fun hE measurable_const).inter
    (measurableSet_eq_fun hD measurable_const).compl).compl
  let F := S.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hS
  have hZ : (∫⁻ A,F A ∂crossoverRingArcShiftPalmMeasure arc a ε u)=0 := by
    rw [lintegral_crossoverRingArcShiftPalmMeasure arc a ε u F hF]
    have hPoint (A : BandMatrix W l) (r : crossoverArcSimpleRoots (p A)) :
        F (crossoverArcAddGaussianShift arc (ε*(u-(r:ℂ)),A))=0 := by
      let s := ε*(u-(r:ℂ))
      have hS' : s/ε=u-(r:ℂ) := by dsimp [s]; field_simp [hε]
      have hU : (r:ℂ)+s/ε=u := by rw [hS']; ring
      have hP := crossoverRingArcPencilPolynomial_translate_shift arc A a hε s
      have hRoot : u∈crossoverArcSimpleRoots (p (crossoverArcAddGaussianShift arc (s,A))) := by
        change u∈crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc
          (crossoverArcAddGaussianShift arc (s,A)) a ε)
        rw [hP,neg_div,← hU]
        exact (crossoverArcSimpleRootShiftEquiv (p A) (s/ε) r).property
      exact indicator_of_notMem (show crossoverArcAddGaussianShift arc (s,A)∉S from not_not.mpr hRoot) _
    simp_rw [hPoint,mul_zero,tsum_zero,lintegral_zero]
  rw [ae_iff]
  change crossoverRingArcShiftPalmMeasure arc a ε u S=0
  simpa [F,lintegral_indicator hS] using hZ

theorem crossoverRingArcShiftPalmMeasure_univ_le (hW : 0<W)
    (arc : Finset (Fin l)) (hArc : arc.Nonempty) (a : Fin l→ℂ) {ε : ℂ} (hε : ε≠0) (u : ℂ) :
    let σ := crossoverArcGaussianShiftVariance W arc*‖ε⁻¹‖₊^2
    crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u univ≤
      (W*arc.card:ℝ≥0∞)*ENNReal.ofReal (circularGaussianDensityReal σ 0) := by
  classical
  intro σ
  have hσ : 0<σ := mul_pos (crossoverArcGaussianShiftVariance_pos arc hW hArc)
    (pow_pos (nnnorm_pos.mpr (inv_ne_zero hε)) _)
  let B := ENNReal.ofReal (circularGaussianDensityReal σ 0)
  have hUniform (A : BandMatrix W l) :
      (∑' r : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),
        circularGaussianDensity σ (u-r))≤(W*arc.card:ℝ≥0∞)*B := by
    let p := crossoverRingArcPencilPolynomial arc A a ε
    let R := crossoverArcSimpleRoots p
    let : Finite R := (finite_crossoverArcSimpleRoots p).to_subtype
    let : Fintype R := Fintype.ofFinite _
    let i (r : R) : p.roots.toFinset := ⟨r,by
      have h : p≠0 := by intro h; have h' := r.property.2; simp [h] at h'
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr r.property.1)⟩
    have hInj : Function.Injective i := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : p.roots.toFinset ↦ (z:ℂ)) h)
    have hP : p.natDegree≤W*arc.card := by
      unfold p crossoverRingArcPencilPolynomial crossoverArcPencilPolynomial
      refine (natDegree_crossoverWeightedPencilPolynomial_le _ _ _).trans ?_
      simp [Finset.card_product,Nat.mul_comm]
    have hCard : Fintype.card R≤W*arc.card := by
      refine (Fintype.card_le_of_injective i hInj).trans ?_
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hP)
    change (∑' r : R,circularGaussianDensity σ (u-r))≤_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _r : R,B := Finset.sum_le_sum (fun r _ ↦ by
        rw [circularGaussianDensity_eq_ofReal hσ]
        exact ENNReal.ofReal_le_ofReal (circularGaussianDensityReal_le_at_zero _ _))
      _ = (Fintype.card R:ℝ≥0∞)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hCard
  calc
    _ = ∫⁻ _A,1 ∂crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u := by simp
    _ = ∫⁻ A,∑' r : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial arc A a ε),
        circularGaussianDensity σ (u-r) ∂crossoverArcCenteredMatrixLaw W arc := by
      rw [lintegral_crossoverRingArcShiftPalmMeasure (W:=W) arc a ε u _ measurable_const]
      simp only [mul_one,σ]
    _ ≤ ∫⁻ _A,(W*arc.card:ℝ≥0∞)*B ∂crossoverArcCenteredMatrixLaw W arc := lintegral_mono hUniform
    _ = _ := by simp [B]

end NHBandPoisson
