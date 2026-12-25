module

public import NHBandPoisson.PoissonResidueColumn
public import NHBandPoisson.OpenRowMarkRemoval

/-! Section 7.3, Steps 5 and 6. The path mark is the original Gaussian
row mark. Retaining half the conditional mass forces a lower bound on the
sum of the norms of the residues over the core. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Matrix

namespace NHBandPoisson

variable {W L l : ℕ}

def poissonOpenMark (Q : BandMatrix W l) (w : ℂ) (i : Site W l) : ℝ :=
  (gaussianRowSpectralMark W Q w i
    (Function.Embedding.subtype (fun j ↦ OpenAdjacent i.1 j.1))).toReal

theorem poissonOpenMark_nonneg (Q : BandMatrix W l) (w : ℂ) (i : Site W l) :
    0≤poissonOpenMark Q w i := ENNReal.toReal_nonneg

theorem poisson_good_marks_sqrt_lower {I : Type*} [Fintype I]
    (core good : Finset I) (hSub : good⊆core) (ω : I→ℝ) (hω : ∀ i,0≤ω i)
    {c s : ℝ} (hc : 0<c) (hs : 0≤s)
    (hΓ : c≤∑ i,ω i) (hHalf : (∑ i,ω i)/2≤∑ i ∈ good,ω i)
    (hGood : ∀ i∈good,c*s≤(Real.sqrt (ω i))⁻¹) :
    c^2*s/2≤∑ i ∈ core,Real.sqrt (ω i) := by
  calc
    _ = c*s*(c/2) := by ring
    _ ≤ c*s*(∑ i ∈ good,ω i) := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hΓ (by norm_num : (0:ℝ)≤2)).trans hHalf) (mul_nonneg hc.le hs)
    _ ≤ ∑ i ∈ good,Real.sqrt (ω i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      refine (mul_le_mul_of_nonneg_right (hGood i hi) (hω i)).trans_eq ?_
      rcases (hω i).eq_or_lt with h | h
      · simp [← h]
      have hpos := Real.sqrt_pos_of_pos h
      rw [inv_mul_eq_div,div_eq_iff hpos.ne',← sq,Real.sq_sqrt h.le]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ ↦ Real.sqrt_nonneg _)

def poissonOpenColumnDifference (X : BandMatrix W L) (Q : BandMatrix W l)
    (e : Site W l → Site W L) (i : Site W l) (w : ℂ) (t : ℝ) :=
  poissonResolventDifference X Q (fun a : AdjacentRowColumns OpenAdjacent i ↦ e a.val)
    (e i) (fun a ↦ a.val) i w t

theorem norm_poisson_residue_eq_mark
    (hW : 0<W) (Q : BandMatrix W l) (w : ℂ) (i : Site W l)
    (hw : Q.charpoly.IsRoot w) (hM : (principalMinor (shiftedBandMatrix Q w) i).det≠0)
    {t : ℝ} (ht : 0<t) :
    ‖(Real.sqrt W:ℂ)⁻¹ • ((t:ℂ) •
      poissonColumn (fun a : AdjacentRowColumns OpenAdjacent i ↦ a.val) i (spectralResidueProjector Q w))‖ =
      t*Real.sqrt 3*Real.sqrt (poissonOpenMark Q w i) := by
  have hw' : (0:ℝ)<W := by exact_mod_cast hW
  unfold poissonOpenMark
  rw [gaussianRowSpectralMark_eq_poissonColumn OpenAdjacent hW Q w i hw hM,
    norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
  field_simp

/-- The contribution of a single row to the area test at an isolated path root. -/
theorem poissonOpenColumn_residue_lower
    (hW : 0<W) (X : BandMatrix W L) (Q : BandMatrix W l)
    (e : Site W l → Site W L) (i : Site W l) {w : ℂ} {t ρ : ℝ} (ht : 0<t) (hρ : 0<ρ)
    (hQ : Q.charpoly.Separable) (hw : Q.charpoly.IsRoot w)
    (hM : (principalMinor (shiftedBandMatrix Q w) i).det≠0)
    (hEmpty : ∀ u : ℂ,‖u‖<ρ → ¬X.charpoly.IsRoot (w+u/t))
    (hAlone : ∀ u : ℂ,0<‖u‖ → ‖u‖<ρ → ¬Q.charpoly.IsRoot (w+u/t)) :
    ENNReal.ofReal (2*Real.pi*ρ*(t*Real.sqrt 3*Real.sqrt (poissonOpenMark Q w i))) ≤
      ∫⁻ u in ball (0:ℂ) ρ, ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i w t u‖ := by
  have hX : ¬X.charpoly.IsRoot w := by simpa using hEmpty 0 (by simpa using hρ)
  rw [← norm_poisson_residue_eq_mark hW Q w i hw hM ht]
  refine poisson_residue_disk_lower hρ
    (measurable_poissonResolventDifference X Q _ _ _ _ w t).norm ?_
    (tendsto_poissonResolventDifference_residue X Q _ _ _ _ ht hX hQ hw)
  intro u hu huρ
  have hd : DifferentiableAt ℂ (fun a : ℂ ↦ w+a/(t:ℂ)) u := by fun_prop
  let j (a : AdjacentRowColumns OpenAdjacent i) := a.val
  have hdx := (differentiableAt_poissonColumn_resolvent X (e ∘ j) (e i) (hEmpty u huρ)).comp u hd
  have hdq := (differentiableAt_poissonColumn_resolvent Q j i (hAlone u hu huρ)).comp u hd
  exact (hdx.sub hdq).const_smul ((Real.sqrt W:ℂ)⁻¹)

/-- A missing match costs at least πρt√3 c²s in integrated column error.
The specializations t = √N and s = W give precisely the scale of (7.5). -/
theorem poissonOpenCore_residue_lower
    (hW : 0<W) (X : BandMatrix W L) (Q : BandMatrix W l)
    (e : Site W l → Site W L) {w : ℂ} {t ρ c s : ℝ} (ht : 0<t) (hρ : 0<ρ)
    (hc : 0<c) (hs : 0≤s)
    (core good : Finset (Site W l)) (hSub : good⊆core)
    (hΓ : c≤∑ i,poissonOpenMark Q w i)
    (hHalf : (∑ i,poissonOpenMark Q w i)/2≤∑ i ∈ good,poissonOpenMark Q w i)
    (hGood : ∀ i∈good,c*s≤(Real.sqrt (poissonOpenMark Q w i))⁻¹)
    (hQ : Q.charpoly.Separable) (hw : Q.charpoly.IsRoot w)
    (hM : ∀ i∈core,(principalMinor (shiftedBandMatrix Q w) i).det≠0)
    (hEmpty : ∀ u : ℂ,‖u‖<ρ → ¬X.charpoly.IsRoot (w+u/t))
    (hAlone : ∀ u : ℂ,0<‖u‖ → ‖u‖<ρ → ¬Q.charpoly.IsRoot (w+u/t)) :
    ENNReal.ofReal (Real.pi*ρ*t*Real.sqrt 3*c^2*s) ≤
      ∑ i ∈ core,∫⁻ u in ball (0:ℂ) ρ,ENNReal.ofReal ‖poissonOpenColumnDifference X Q e i w t u‖ := by
  have h := poisson_good_marks_sqrt_lower core good hSub _ (poissonOpenMark_nonneg Q w)
    hc hs hΓ hHalf hGood
  let A := 2*Real.pi*ρ*(t*Real.sqrt 3)
  have hA : 0≤A := by unfold A; positivity
  calc
    _ = ENNReal.ofReal (A*(c^2*s/2)) := by unfold A; congr 1; ring
    _ ≤ ENNReal.ofReal (A*(∑ i ∈ core,Real.sqrt (poissonOpenMark Q w i))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h hA)
    _ ≤ _ := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg hA (Real.sqrt_nonneg _))]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      unfold A
      rw [mul_assoc (2*Real.pi*ρ)]
      exact poissonOpenColumn_residue_lower hW X Q e i ht hρ hQ hw (hM i hi) hEmpty hAlone

end NHBandPoisson
