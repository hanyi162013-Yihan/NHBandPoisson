module

public import NHBandPoisson.GaussianHolomorphicContinuity
public import NHBandPoisson.RingGammaKacRiceDensity
public import NHBandPoisson.RowMarkedJacobianNumerator
public import NHBandPoisson.OpenRegularSpectralMoment

/-! Cofactors on the conditional fibers are holomorphic in the spectral
parameter. The marked density therefore has a continuous representative. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private abbrev GammaCofactors (W ℓ : ℕ) :=
  Σ a : Site W ℓ, AdjacentRowColumns Adjacent a

private noncomputable def gammaCofactor (i : Site W ℓ) (q : GammaCofactors W ℓ)
    (p : RingEigenlineFiber i) (z : ℂ) : ℂ :=
  (ringFiberShiftedMatrix i p z).adjugate q.2.val q.1

private theorem measurable_gammaCofactor (i : Site W ℓ) (q : GammaCofactors W ℓ) :
    Measurable (fun p : RingEigenlineFiber i × ℂ ↦ gammaCofactor i q p.1 p.2) :=
  (continuous_id.matrix_adjugate.matrix_elem q.2.val q.1).measurable.comp
    (measurable_ringFiberShiftedMatrix i)

private theorem differentiable_gammaCofactor (i : Site W ℓ) (q : GammaCofactors W ℓ)
    (p : RingEigenlineFiber i) : Differentiable ℂ (gammaCofactor i q p) := by
  let v := ringFiberVector i p.1
  let A := conditionedMatrix v 0 p.2
  let B := conditionedMatrix v v 0-1
  have h (z : ℂ) : ringFiberShiftedMatrix i p z=A+z • B := by
    change conditionedMatrix v (z • v) p.2-z • 1=A+z • B
    rw [conditionedMatrix_smul_spectral_affine]
    change A+z • conditionedMatrix v v 0-z • 1=A+z • B
    rw [show B=conditionedMatrix v v 0-1 from rfl,smul_sub,add_sub_assoc]
  unfold gammaCofactor
  simp_rw [h]
  exact differentiable_adjugate_entry_affine A B q.2.val q.1

private noncomputable def gammaBaseWeight (i : Site W ℓ) (p : RingEigenlineFiber i) : ℝ≥0∞ :=
  ringFiberBaseWeight i p*ENNReal.ofReal (1/(3*(W:ℝ)))

private theorem measurable_gammaBaseWeight (i : Site W ℓ) : Measurable (gammaBaseWeight i) :=
  (measurable_ringFiberBaseWeight i).mul_const _

private noncomputable def gammaCofactorDensity (i : Site W ℓ) (q : GammaCofactors W ℓ) : ℂ → ℝ≥0∞ :=
  gaussianHolomorphicMixture (ringFiberMeasure i) (gammaBaseWeight i) (ringFiberCost i) (gammaCofactor i q)

set_option maxHeartbeats 1200000 in
private theorem ringGammaKacRiceDensity_eq_sum (i : Site W ℓ) (z : ℂ) :
    ringGammaKacRiceDensity i z=∑ q : GammaCofactors W ℓ, gammaCofactorDensity i q z := by
  unfold gammaCofactorDensity gaussianHolomorphicMixture
  rw [← lintegral_finsetSum _]
  · unfold ringGammaKacRiceDensity
    apply lintegral_congr
    intro p
    let u (q : GammaCofactors W ℓ) := ‖gammaCofactor i q p z‖^2
    let r := Real.exp (-ringFiberCost i p*‖z‖^2)
    have hG : gammaAdjugateNumerator Adjacent (ringFiberShiftedMatrix i p z)=
        (∑ q : GammaCofactors W ℓ, u q)/(3*(W:ℝ)) := by
      unfold gammaAdjugateNumerator
      rw [Fintype.sum_sigma]
      rfl
    rw [hG]
    change ringFiberBaseWeight i p*ENNReal.ofReal (r*((∑ q : GammaCofactors W ℓ, u q)/(3*(W:ℝ))))=
      ∑ q : GammaCofactors W ℓ, (ringFiberBaseWeight i p*ENNReal.ofReal (1/(3*(W:ℝ))))*
        ENNReal.ofReal (r*u q)
    rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by unfold r u; positivity)]
    rw [mul_assoc,← ENNReal.ofReal_mul (by positivity),← Finset.mul_sum]
    congr 2
    ring
  · intro q _
    let T (p : RingEigenlineFiber i) : RingEigenlineFiber i × ℂ := (p,z)
    have hT : Measurable T := measurable_id.prodMk measurable_const
    let g (p : RingEigenlineFiber i × ℂ) :=
      gaussianHolomorphicWeight (ringFiberCost i p.1) (gammaCofactor i q p.1) p.2
    have hg : Measurable g := measurable_gaussianHolomorphicWeight_joint
      (measurable_ringFiberCost i) (measurable_gammaCofactor i q)
    have hOf : Measurable (fun p : RingEigenlineFiber i ↦ ENNReal.ofReal (g (T p))) :=
      ENNReal.measurable_ofReal.comp (hg.comp hT)
    exact (measurable_gammaBaseWeight i).mul hOf

set_option maxHeartbeats 2000000 in
theorem ringGammaKacRiceDensity_ne_top_continuousAt (hW : 0<W) (hℓ : 4≤ℓ) (hℓ₀ : 0<ℓ) (z : ℂ) :
    let D := ringGammaKacRiceDensity (firstBandSite hW hℓ₀)
    D z≠⊤ ∧ ContinuousAt (fun w ↦ (D w).toReal) z := by
  intro D
  let i := firstBandSite hW hℓ₀
  let N := ((W*ℓ:ℕ):ℝ)
  let R := 1/(N+1)
  have hN : 0≤N := by unfold N; positivity
  have hR : 0<R := by unfold R; positivity
  have hScale (p : RingEigenlineFiber i) : ringFiberCost i p*R^2≤24 := by
    refine (mul_le_mul_of_nonneg_right (ringFiberCost_le i p) (sq_nonneg R)).trans ?_
    change 3*N*R^2≤24
    unfold R
    rw [div_pow,one_pow,mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hN,sq_nonneg N])
  have hD (w : ℂ) : D w=∑ q : GammaCofactors W ℓ, gammaCofactorDensity i q w :=
    ringGammaKacRiceDensity_eq_sum i w
  have hComp (w : ℂ) (q : GammaCofactors W ℓ) :
      gammaCofactorDensity i q w≠⊤ ∧ ContinuousAt (fun u ↦ (gammaCofactorDensity i q u).toReal) w := by
    let μ := (volume : Measure ℂ).restrict (ball w R)
    have hAe := ae_restrict_of_ae (s := ball w R)
      (ae_ringMarkedDensity_one_eq_ringGammaKacRiceDensity hW hℓ hℓ₀)
    have hMarked : ∀ᵐ u ∂μ, D u≤ENNReal.ofReal (1/Real.pi) :=
      hAe.mono fun u hu ↦ by
        change ringGammaKacRiceDensity (firstBandSite hW hℓ₀) u≤_
        rw [← hu]
        exact boxMarkedDensity_one_le _ hW hℓ₀ u
    have hM : (∫⁻ u, D u ∂μ)≠⊤ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hMarked)
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top.ne)
    have hLE (u : ℂ) : gammaCofactorDensity i q u≤D u := by
      rw [hD]
      exact Finset.single_le_sum (f := fun q ↦ gammaCofactorDensity i q u) (fun _ _ ↦ zero_le) (Finset.mem_univ q)
    exact gaussianHolomorphicMixture_ne_top_continuousAt (ringFiberMeasure i) (gammaBaseWeight i)
      (ringFiberCost i) (gammaCofactor i q) (measurable_gammaBaseWeight i) (measurable_ringFiberCost i)
      (measurable_gammaCofactor i q) (differentiable_gammaCofactor i q) (ringFiberCost_nonneg i)
      w hR hScale (ne_top_of_le_ne_top hM (lintegral_mono hLE))
  have hTop (w : ℂ) : D w≠⊤ := by
    rw [hD]
    exact ENNReal.sum_ne_top.mpr fun q _ ↦ (hComp w q).1
  refine ⟨hTop z,?_⟩
  have hReal (w : ℂ) : (D w).toReal=∑ q : GammaCofactors W ℓ, (gammaCofactorDensity i q w).toReal := by
    rw [hD]
    exact ENNReal.toReal_sum (fun q _ ↦ (hComp w q).1)
  simp_rw [hReal]
  have hAll (q : GammaCofactors W ℓ) : Continuous (fun w ↦ (gammaCofactorDensity i q w).toReal) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hComp w q).2
  exact (continuous_finsetSum _ (fun q _ ↦ hAll q)).continuousAt

end NHBandPoisson
