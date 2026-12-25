module

public import NHBandPoisson.RevisedOpenCentered

/-! Both open-path disk observables integrated against one scalar
Gibbs factor. All remaining dependence on the insertion is carried by a
mixed determinant of normalized row moments. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal Matrix

namespace NHBandPoisson.RevisedOpen

variable {k n : ℕ}

def profileMass (y : Fin n → ℝ) := pinnedProfileMass (openPathCumulativeLog y)

theorem profileMass_pos (y : Fin n → ℝ) (b : Fin (n+1)) : 0<profileMass y b :=
  pinnedProfileMass_pos_of_log _ _

def commonWeight (W : ℕ) (z : ℂ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (openFullActionConstant W (n+1) z *
    Real.exp (-(W:ℝ)*openPathPotential (fun _ ↦ ‖z‖^2) y)) *
    (ENNReal.ofReal (normalization W (profileMass y)))⁻¹

def gaussianDisk (k n : ℕ) (z : ℂ) (r : ℝ) (f : ℂ → (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  pinnedChartMassConstantWidth k n * ∫⁻ w in ball z r, ∫⁻ y,
    commonWeight (k+1) w y * ENNReal.ofReal (f w y)

def gaussianMean (k n : ℕ) (z : ℂ) (r : ℝ) (f : ℂ → (Fin n → ℝ) → ℝ) : ℝ :=
  (gaussianDisk k n z r f).toReal / ((((k+1)*(n+1):ℕ):ℝ)*(Real.pi*r^2))

def spectralFunction (k : ℕ) (I : Finset (Fin (n+1))) (w : ℂ) (y : Fin n → ℝ) :=
  (determinantMoment (spectralMoment (0 : Fin (k+1)) w (profileMass y) I)).re

def markedFunction (k : ℕ) (b : Fin (n+1)) (w : ℂ) (y : Fin n → ℝ) :=
  (determinantMoment (markedMoment (0 : Fin (k+1)) w (profileMass y) b)).re

theorem gaussianDisk_eq {N : BandMatrix (k+1) (n+1) → ℝ} (hN : Continuous N)
    (hI : BlockInvariant N) {f : ℂ → (Fin n → ℝ) → ℝ}
    (h : ∀ w y,ENNReal.ofReal (normalization (k+1) (profileMass y))*
        residualMean N w (alignedVector 0 (profileMass y))=ENNReal.ofReal (f w y))
    (z : ℂ) (r : ℝ) :
    gaussianDisk k n z r f=cofactorDisk (Nat.succ_pos k) (Nat.succ_pos n) z r N := by
  rw [disk_increment_integral hN hI,gaussianDisk]
  congr 1
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro y
  have hp := ENNReal.ofReal_pos.mpr (normalization_pos (Nat.succ_pos k) (profileMass_pos y))
  rw [commonWeight,← h w y,mul_assoc,← mul_assoc (ENNReal.ofReal _)⁻¹,
    ENNReal.inv_mul_cancel hp.ne' ENNReal.ofReal_ne_top,one_mul]
  simp only [incrementWeight,profileWeight,pathLogMassIncrements_pinnedProfileMass,profileMass]

theorem pathColumnDisk_gaussian (hn : 0<n) (I : Finset (Fin (n+1))) (z : ℂ) (r : ℝ) :
    pathColumnDisk (k+1) I z r=gaussianDisk k n z r (spectralFunction k I) := by
  rw [pathColumnDisk_kacRice (Nat.succ_pos k) (Nat.succ_pos n)]
  exact (gaussianDisk_eq (continuous_traceNumerator I) (trace_invariant I)
    (fun w y ↦ normalized_spectral_moment hn 0 w (profileMass_pos y) I) z r).symm

theorem blockDisk_gaussian (hn : 0<n) (b : Fin (n+1)) (z : ℂ) (r : ℝ) :
    cofactorDisk (Nat.succ_pos k) (Nat.succ_pos n) z r (blockNumerator b)=
      gaussianDisk k n z r (markedFunction k b) :=
  (gaussianDisk_eq (continuous_blockNumerator b) (block_invariant b)
    (fun w y ↦ normalized_marked_moment hn 0 w (profileMass_pos y) b) z r).symm

theorem pathColumnMean_gaussian (hn : 0<n) (I : Finset (Fin (n+1))) (z : ℂ) (r : ℝ) :
    pathColumnMean (k+1) I z r=gaussianMean k n z r (spectralFunction k I) := by
  rw [pathColumnMean,pathColumnDisk_gaussian hn,gaussianMean]

theorem blockMean_gaussian (hn : 0<n) (b : Fin (n+1)) (z : ℂ) (r : ℝ) :
    blockMean (Nat.succ_pos k) (Nat.succ_pos n) b z r=gaussianMean k n z r (markedFunction k b) := by
  rw [blockMean,blockDisk_gaussian hn,gaussianMean]

end NHBandPoisson.RevisedOpen
