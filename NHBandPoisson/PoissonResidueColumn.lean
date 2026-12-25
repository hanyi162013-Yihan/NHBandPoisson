module

public import NHBandPoisson.PoissonResidueDisk
public import NHBandPoisson.OpenResolventFractionalDisk
public import NHBandPoisson.ResolventPencilDerivative
public import NHBandPoisson.SpectralRowReindex
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Step 6 of Section 7.3 on the actual resolvent columns. The restriction
of the ring column and that of the path column take values in the same
Euclidean space. No choice of left and right eigenvectors is needed. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W L l : ℕ} {J : Type*} [Fintype J]

def poissonColumn (j : J→Site W L) (i : Site W L) (A : BandMatrix W L) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun a ↦ A (j a) i)

omit [Fintype J] in
theorem continuous_poissonColumn (j : J→Site W L) (i : Site W L) :
    Continuous (poissonColumn j i) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : J ↦ ℂ)
  exact e.symm.continuous.comp (continuous_pi fun a ↦ continuous_apply_apply (j a) i)

theorem differentiableAt_poissonColumn_resolvent (A : BandMatrix W L)
    (j : J→Site W L) (i : Site W L) {z : ℂ} (hz : ¬A.charpoly.IsRoot z) :
    DifferentiableAt ℂ (fun w ↦ poissonColumn j i (shiftedBandMatrix A w)⁻¹) z := by
  have hdet : (shiftedBandMatrix A z).det≠0 := by
    rw [← eval_shiftedDetPolynomial]
    exact mt (eval_shiftedDetPolynomial_eq_zero_iff_isRoot A z).mp hz
  exact differentiableAt_euclidean.mpr fun a ↦
    (analyticAt_shiftedBandMatrix_inv_apply A (j a) i hdet).differentiableAt

/-- Column difference in the local coordinate u = t(z-w) about a path eigenvalue w. -/
def poissonResolventDifference (X : BandMatrix W L) (Q : BandMatrix W l)
    (jX : J→Site W L) (iX : Site W L) (jQ : J→Site W l) (iQ : Site W l)
    (w : ℂ) (t : ℝ) (u : ℂ) : EuclideanSpace ℂ J :=
  ((Real.sqrt W:ℂ)⁻¹) •
    (poissonColumn jX iX (shiftedBandMatrix X (w+u/t))⁻¹-
     poissonColumn jQ iQ (shiftedBandMatrix Q (w+u/t))⁻¹)

theorem measurable_poissonResolventDifference (X : BandMatrix W L) (Q : BandMatrix W l)
    (jX : J→Site W L) (iX : Site W L) (jQ : J→Site W l) (iQ : Site W l)
    (w : ℂ) (t : ℝ) :
    Measurable (poissonResolventDifference X Q jX iX jQ iQ w t) := by
  have h : Measurable (fun u : ℂ ↦ w+u/(t:ℂ)) := by fun_prop
  have hc : Measurable (fun _ : ℂ ↦ (Real.sqrt W:ℂ)⁻¹) := measurable_const
  exact hc.smul
    (((continuous_poissonColumn jX iX).measurable.comp
      (measurable_shiftedBandMatrix_inverse_joint.comp (measurable_const.prodMk h))).sub
     ((continuous_poissonColumn jQ iQ).measurable.comp
      (measurable_shiftedBandMatrix_inverse_joint.comp (measurable_const.prodMk h))))

set_option maxHeartbeats 1000000 in
theorem tendsto_poissonResolventDifference_residue
    (X : BandMatrix W L) (Q : BandMatrix W l)
    (jX : J→Site W L) (iX : Site W L) (jQ : J→Site W l) (iQ : Site W l)
    {w : ℂ} {t : ℝ} (ht : 0<t) (hX : ¬X.charpoly.IsRoot w)
    (hQ : Q.charpoly.Separable) (hw : Q.charpoly.IsRoot w) :
    Tendsto (fun u : ℂ ↦ u • poissonResolventDifference X Q jX iX jQ iQ w t u)
      (𝓝[≠] 0) (𝓝 (((Real.sqrt W:ℂ)⁻¹) • ((t:ℂ) •
        poissonColumn jQ iQ (spectralResidueProjector Q w)))) := by
  let z (u : ℂ) := w+u/(t:ℂ)
  have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 w) := by
    have he : z 0=w := by simp [z]
    exact he ▸ (show Tendsto z (𝓝[≠] 0) (𝓝 (z 0)) from
      (show Continuous z by unfold z; fun_prop).continuousWithinAt)
  have hz' : Tendsto z (𝓝[≠] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u≠0 at hu
    change w+u/(t:ℂ)≠w
    simpa only [ne_eq,add_eq_left] using div_ne_zero hu ht'
  have hxdet : (shiftedBandMatrix X w).det≠0 := by
    rw [← eval_shiftedDetPolynomial]
    exact mt (eval_shiftedDetPolynomial_eq_zero_iff_isRoot X w).mp hX
  have hx := ((continuous_poissonColumn jX iX).tendsto _).comp
    ((continuousAt_shiftedMatrix_inverse hxdet).tendsto.comp hz)
  have hq := ((continuous_poissonColumn jQ iQ).tendsto _).comp
    ((tendsto_resolvent_simple_projector Q hQ hw).comp hz')
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((hu.smul hx).add (hq.const_smul (t:ℂ))).const_smul ((Real.sqrt W:ℂ)⁻¹)
  rw [zero_smul,zero_add] at h
  refine h.congr fun u ↦ ?_
  ext a
  simp only [Function.comp_apply,poissonResolventDifference,poissonColumn,PiLp.smul_apply,
    PiLp.add_apply,PiLp.sub_apply,Matrix.smul_apply,smul_eq_mul,z]
  field_simp
  ring

/-- The projector gives the exact row mark from the original Kac–Rice code. -/
theorem gaussianRowSpectralMark_eq_poissonColumn
    (R : Fin l→Fin l→Prop) [DecidableRel R] (hW : 0<W)
    (Q : BandMatrix W l) (w : ℂ) (i : Site W l)
    (hw : Q.charpoly.IsRoot w) (hM : (principalMinor (shiftedBandMatrix Q w) i).det≠0) :
    (gaussianRowSpectralMark W Q w i (Function.Embedding.subtype (fun j ↦ R i.1 j.1))).toReal =
      ‖poissonColumn (fun a : AdjacentRowColumns R i ↦ a.val) i (spectralResidueProjector Q w)‖^2/
      (3*(W:ℝ)) := by
  rw [gaussianRowSpectralMark_eq_columnProjectorMass R hW Q w i hw hM,
    ENNReal.toReal_ofReal (by positivity),EuclideanSpace.norm_sq_eq]
  rfl

end NHBandPoisson
