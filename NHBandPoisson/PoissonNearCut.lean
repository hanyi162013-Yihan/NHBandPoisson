module

public import NHBandPoisson.PoissonResidueL1
public import NHBandPoisson.PoissonColumnOnePoint
public import NHBandPoisson.PoissonNearestAtomCoincidenceBounds

/-! Section 7.3. The path estimates below are all stated before matching.
In particular the discard estimate makes no assertion about eigenvalues
of the uncut ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

def poissonPathCore (W L l : ℕ) : Finset (Site W l) :=
  Finset.univ.filter fun i ↦
    3*poissonCoreDepth W L ≤ i.1.val ∧ i.1.val+3*poissonCoreDepth W L<l

/-- A balanced cut in the regime (6.3). -/
structure PoissonNearCut (δ : ℝ) (W L : ℕ→ℕ) (z : ℕ→ℂ)
    (P : ∀ n,OpenPathPartition (L n)) : Prop where
  delta_pos : 0<δ
  delta_lt : δ<1
  width : ∀ n,1≤W n
  length : ∀ n,4≤L n
  center : ∀ n,z n∈bulk δ
  aspect : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop
  near : ∀ n,poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)
  sizes : ∀ᶠ n in atTop,IsPoissonNearPartition (W n) (L n) (P n)

def poissonCutScale (W L : ℕ→ℕ) (z : ℕ→ℂ) (n : ℕ) : ℝ :=
  Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))

def poissonCutCore {L : ℕ→ℕ} (W : ℕ→ℕ) (P : ∀ n,OpenPathPartition (L n))
    (n : ℕ) (j : (P n).Leaf) : Finset (Site (W n) ((P n).leafLength j)) :=
  poissonPathCore (W n) (L n) ((P n).leafLength j)

/-- The specialization of (6.4) to the columns used in Step 3, with K=1. -/
def PoissonNearColumnDecay : Prop :=
  ∀ (δ : ℝ) (W L : ℕ→ℕ) (z : ℕ→ℂ) (P : ∀ n,OpenPathPartition (L n)),
    PoissonNearCut δ W L z P → ∀ R>0,∃ d>0,∃ C≥0,∃ D≥0,∀ᶠ n in atTop,
      ∀ j,∀ i∈poissonCutCore W P n j,∀ u∈ball (0:ℂ) (R+1),
        (∫⁻ X,(P n).poissonLeafColumn j i (z n) (poissonCutScale W L z n) X u
          ∂matrixLaw (W n) (L n))≤
          ENNReal.ofReal (C*Real.exp (-d*(poissonCoreDepth (W n) (L n):ℝ)/W n)+D/(W n:ℝ))

/-- Discarding bad marks, multiple hits on one path and close pairs on
distinct paths has arbitrarily small expected cost. The order of choices
keeps both thresholds fixed as the dimension tends to infinity. -/
def PoissonNearRetention : Prop :=
  ∀ (δ : ℝ) (W L : ℕ→ℕ) (z : ℕ→ℂ) (P : ∀ n,OpenPathPartition (L n)),
    PoissonNearCut δ W L z P → ∀ K>0,∀ r>0,∀ η>0,∀ ρ₀>0,
      ∃ c>0,∃ ρ>0,ρ≤ρ₀ ∧ ∀ᶠ n in atTop,∀ u : ℂ,‖u‖≤K →
        ∃ H : BandMatrix (W n) (L n)→ℝ≥0∞,(∫⁻ A,H A ∂matrixLaw (W n) (L n))≤ENNReal.ofReal η ∧
          ∀ᵐ A ∂matrixLaw (W n) (L n),∃ S,
            (P n).PoissonRetained (poissonCutCore W P n) A (z n) u (poissonCutScale W L z n)
              (K+r) ρ c r S ∧
            ENNReal.ofReal (configurationDiskCount
              ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A) u (r-ρ))≤
              (S.card:ℝ≥0∞)+H A

theorem poisson_inner_disk_area_loss {η r : ℝ} (hη : 0<η) (hr : 0<r) :
    ∃ ρ₀>0,ρ₀≤1 ∧ ∀ ρ : ℝ,0<ρ → ρ≤ρ₀ → ∀ u : ℂ,
      volume.real (ball u r)-volume.real (ball u (r-ρ))≤η := by
  refine ⟨min 1 (min r (η/(2*Real.pi*r))),by positivity,min_le_left _ _,?_⟩
  intro ρ hρ hρ₀ u
  have h := (le_min_iff.mp (le_min_iff.mp hρ₀).2)
  rw [PlanarPoissonSample.volumeReal_complex_ball _ hr.le,
    PlanarPoissonSample.volumeReal_complex_ball _ (sub_nonneg.mpr h.1)]
  nlinarith [(le_div_iff₀ (by positivity : 0<2*Real.pi*r)).mp h.2,
    mul_nonneg Real.pi_pos.le (sq_nonneg ρ)]

theorem poisson_disk_subwindow {K r ρ : ℝ} {u : ℂ} (hu : ‖u‖≤K) (hρ : ρ≤r) :
    ball u ρ⊆closedBall (0:ℂ) (K+r) := by
  intro w hw
  rw [mem_closedBall]
  rw [mem_ball] at hw
  exact (dist_triangle w u 0).trans (by rw [dist_zero_right]; linarith)

end NHBandPoisson
