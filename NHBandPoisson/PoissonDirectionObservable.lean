module

public import NHBandPoisson.PoissonDirectionFrame
public import NHBandPoisson.PoissonDirectionRefresh
public import NHBandPoisson.RevisedCoreMoments

/-! Homogeneous observables for the moving three-block window of a resolvent
column. The cut uses the full central block, including the source row. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}


variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def DirectionInvariant (f : EuclideanSpace ℂ J → ℝ≥0∞) : Prop :=
  ∀ (t : ℂ), t ≠ 0 → ∀ u, f (t • u) = f u

theorem revisedCoreDirection_smul (A : Matrix I J ℂ) (t : ℂ) (ht : t ≠ 0)
    (u : EuclideanSpace ℂ J) :
    revisedCoreDirection W A (t • u) = revisedCoreDirection W A u := by
  unfold revisedCoreDirection
  rw [map_smul,norm_smul,norm_smul,mul_left_comm (revisedCoreHS W A),
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht)]

theorem measurable_revisedCoreDirection (W : ℕ) :
    Measurable (fun p : Matrix I J ℂ × EuclideanSpace ℂ J ↦
      revisedCoreDirection W p.1 p.2) := by
  have h : Continuous (fun p : Matrix I J ℂ × EuclideanSpace ℂ J ↦
      p.1.toEuclideanLin p.2) := by
    exact (PiLp.continuous_toLp 2 (fun _ : I ↦ ℂ)).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 (fun _ : J ↦ ℂ)).comp continuous_snd))
  unfold revisedCoreDirection revisedCoreHS
  exact (h.measurable.norm.div (((measurable_matrixSquareMass.comp
    measurable_fst).sqrt.div_const _).mul measurable_snd.norm)).pow_const 2

abbrev DirectionWindow (W : ℕ) (a : Fin n) := EuclideanSpace ℂ (RevisedCoreIndex W a)

def directionColumn (e : Site W n ↪ Site W L) (i : Site W n) (a : Fin n) (w : ℂ)
    (X : BandMatrix W L) : DirectionWindow W a :=
  revisedCoreWindow a (revisedCoreColumn X w (e i) ∘ e)

theorem measurable_directionColumn (e : Site W n ↪ Site W L) (i : Site W n)
    (a : Fin n) (w : ℂ) : Measurable (directionColumn e i a w) :=
  (continuous_poissonColumn (fun j : RevisedCoreIndex W a ↦ e j.val) (e i)).measurable.comp
    (measurable_shiftedBandMatrix_inverse_joint.comp (measurable_id.prodMk measurable_const))

variable {a : Fin n}

def directionCenter (a : Fin n) (j : Fin W) : RevisedCoreIndex W a :=
  ⟨(a,j),Or.inl rfl⟩

def directionEnergy (w : ℂ) (u : DirectionWindow W a) : ℝ :=
  3 * ‖w‖^2 * (∑ j : Fin W, ‖u (directionCenter a j)‖^2) / ‖u‖^2

theorem measurable_directionEnergy (w : ℂ) :
    Measurable (directionEnergy (W := W) (a := a) w) := by
  unfold directionEnergy
  refine (measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)).div
    (measurable_id.norm.pow_const 2)
  exact (PiLp.continuous_apply _ _ (directionCenter a j)).measurable.norm.pow_const 2

theorem directionEnergy_smul (w t : ℂ) (ht : t ≠ 0) (u : DirectionWindow W a) :
    directionEnergy w (t • u) = directionEnergy w u := by
  unfold directionEnergy
  simp only [PiLp.smul_apply,norm_smul,mul_pow,← Finset.mul_sum]
  rw [mul_left_comm (3 * ‖w‖^2),mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))]

def directionObservable (w : ℂ) (c : ℝ) (A : Matrix I (RevisedCoreIndex W a) ℂ)
    (u : DirectionWindow W a) : ℝ≥0∞ :=
  if directionEnergy w u ≤ 1-c then ENNReal.ofReal (revisedCoreDirection W A u) else 0

theorem measurable_directionObservable (w : ℂ) (c : ℝ) :
    Measurable (fun p : Matrix I (RevisedCoreIndex W a) ℂ × DirectionWindow W a ↦
      directionObservable w c p.1 p.2) :=
  Measurable.ite (measurableSet_le ((measurable_directionEnergy w).comp measurable_snd)
    measurable_const) (measurable_revisedCoreDirection W).ennreal_ofReal measurable_const

theorem directionObservable_invariant (w : ℂ) (c : ℝ)
    (A : Matrix I (RevisedCoreIndex W a) ℂ) :
    DirectionInvariant (directionObservable w c A) := by
  intro t ht u
  unfold directionObservable
  rw [directionEnergy_smul w t ht,revisedCoreDirection_smul A t ht]

end NHBandPoisson

