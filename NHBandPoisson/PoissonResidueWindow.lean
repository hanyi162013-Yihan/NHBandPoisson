module

public import NHBandPoisson.PoissonResidueMarks
public import NHBandPoisson.ComplexDiskDerivativeBound
public import NHBandPoisson.PoissonNearColumnScale
public import NHBandPoisson.ScaledSpectralDiskCount

/-! Section 7.3, Step 6. Use a common observation window for every pole.
The cost of an isolated unmatched eigenvalue can therefore be compared
with a measurable random variable independent of the choice of pole. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W L l : ℕ}

theorem poissonOpenColumn_area_le
    (X : BandMatrix W L) (Q : BandMatrix W l)
    (e : Site W l → Site W L) (i : Site W l) {w z : ℂ} {t ρ R : ℝ}
    (ht : 0<t) (hρ : ρ≤1) (hw : ‖(t:ℂ)*(w-z)‖≤R) :
    (∫⁻ u in ball (0:ℂ) ρ,ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i w t u‖) ≤
      ∫⁻ u in ball (0:ℂ) (R+1),ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i z t u‖ := by
  let a := (t:ℂ)*(w-z)
  let F (u : ℂ) := ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i z t u‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_poissonResolventDifference X Q _ _ _ _ z t).norm
  have he (u : ℂ) : w+u/t=z+(u+a)/t := by
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    unfold a
    field_simp
    ring
  calc
    _ = ∫⁻ u in ball (0:ℂ) ρ,F (u+a) := by
      apply lintegral_congr
      intro u
      unfold F poissonOpenColumnDifference poissonResolventDifference
      rw [he]
    _ = ∫⁻ u in ball a ρ,F u := lintegral_add_center_ball hF a ρ
    _ ≤ _ := by
      apply lintegral_mono_set
      intro u hu
      rw [mem_ball] at hu ⊢
      exact (dist_triangle u a 0).trans_lt (by rw [dist_zero_right]; change ‖a‖≤R at hw; linarith)

/-- A path contributes at most one isolated miss. The pole at w is in
the original spectral coordinate and its isolation radius is ρ/t. -/
def PoissonCoreMiss (X : BandMatrix W L) (Q : BandMatrix W l)
    (core : Finset (Site W l)) (z : ℂ) (t R ρ c s : ℝ) : Prop :=
  ∃ w : ℂ, ‖(t:ℂ)*(w-z)‖≤R ∧ Q.charpoly.Separable ∧ Q.charpoly.IsRoot w ∧
    (∀ i∈core,(principalMinor (shiftedBandMatrix Q w) i).det≠0) ∧
    (∀ u : ℂ,‖u‖<ρ → ¬X.charpoly.IsRoot (w+u/t)) ∧
    (∀ u : ℂ,0<‖u‖ → ‖u‖<ρ → ¬Q.charpoly.IsRoot (w+u/t)) ∧
    c≤∑ i,poissonOpenMark Q w i ∧ ∃ good : Finset (Site W l),good⊆core ∧
      (∑ i,poissonOpenMark Q w i)/2≤∑ i ∈ good,poissonOpenMark Q w i ∧
      ∀ i∈good,c*s≤(Real.sqrt (poissonOpenMark Q w i))⁻¹

theorem poissonCoreMiss_area_le (hW : 0<W) (X : BandMatrix W L) (Q : BandMatrix W l)
    (e : Site W l → Site W L) (core : Finset (Site W l)) {z : ℂ} {t R ρ c s : ℝ}
    (ht : 0<t) (hρ : 0<ρ) (hρ' : ρ≤1) (hc : 0<c) (hs : 0≤s)
    (hMiss : PoissonCoreMiss X Q core z t R ρ c s) :
    ENNReal.ofReal (Real.pi*ρ*t*Real.sqrt 3*c^2*s) ≤ ∑ i ∈ core,
      ∫⁻ u in ball (0:ℂ) (R+1),ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i z t u‖ := by
  obtain ⟨w,hwR,hQ,hw,hM,hX,hA,hΓ,good,hSub,hHalf,hGood⟩ := hMiss
  exact (poissonOpenCore_residue_lower hW X Q e ht hρ hc hs core good hSub hΓ hHalf hGood
    hQ hw hM hX hA).trans (Finset.sum_le_sum fun i _ ↦
      poissonOpenColumn_area_le X Q e i ht hρ' hwR)

namespace OpenPathPartition

def poissonLeafColumn (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (z : ℂ) (t : ℝ) (X : BandMatrix W L) (u : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖poissonOpenColumnDifference X (P.leafMatrix (cutPeriodicWrap X) j)
    (P.leafSiteEmbedding W j) i z t u‖

theorem measurable_poissonLeafColumn (P : OpenPathPartition L) (j : P.Leaf)
    (i : Site W (P.leafLength j)) (z : ℂ) (t : ℝ) :
    Measurable (Function.uncurry (P.poissonLeafColumn j i z t)) := by
  let e := P.leafSiteEmbedding W j
  have hQ : Measurable (fun p : BandMatrix W L × ℂ ↦ P.leafMatrix (cutPeriodicWrap p.1) j) :=
    (((continuous_cutPeriodicWrap W L).comp continuous_fst).matrix_submatrix e e).measurable
  have h : Measurable (fun p : BandMatrix W L × ℂ ↦ z+p.2/(t:ℂ)) := by fun_prop
  have hc : Measurable (fun _ : BandMatrix W L × ℂ ↦ (Real.sqrt W:ℂ)⁻¹) := measurable_const
  let a (k : AdjacentRowColumns OpenAdjacent i) := k.val
  exact ENNReal.measurable_ofReal.comp (hc.smul
    (((continuous_poissonColumn (e ∘ a) (e i)).measurable.comp
      (measurable_shiftedBandMatrix_inverse_joint.comp (measurable_fst.prodMk h))).sub
     ((continuous_poissonColumn a i).measurable.comp
      (measurable_shiftedBandMatrix_inverse_joint.comp (hQ.prodMk h))))).norm

end OpenPathPartition

end NHBandPoisson
