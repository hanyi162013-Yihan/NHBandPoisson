module

public import NHBandPoisson.CrossoverConeActualUnitaryInvariance
public import NHBandPoisson.CrossoverConeWeylFactorIndependence

/-! The free cone semigroup descends to the strict logarithmic Weyl
chamber. This includes propagation from arbitrary positive starts after
the first positive-time transition enters the strict chamber. -/

public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "X[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

theorem measurable_crossoverConeDiagonalState (k : ℕ) :
    Measurable (crossoverConeDiagonalState : X[k] → P[k]) := by
  apply Measurable.subtype_mk
  exact (continuous_matrix fun i j ↦ by
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i))
    · exact continuous_const).measurable

def crossoverFreeWeylStrictChamberKernel (k : ℕ) (T : ℝ) : Kernel Y[k+1] Y[k+1] :=
  (crossoverFreeWeylConeChamberKernel k T).comap
    (fun x ↦ crossoverConeDiagonalState x.val)
    ((measurable_crossoverConeDiagonalState (k+1)).comp measurable_subtype_coe)

theorem crossoverFreeWeylStrictChamberKernel_apply (k : ℕ) (T : ℝ) (x : Y[k+1]) :
    crossoverFreeWeylStrictChamberKernel k T x =
      crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState x.val) :=
  Kernel.comap_apply _ _ x

instance (k : ℕ) (T : ℝ) : IsMarkovKernel (crossoverFreeWeylStrictChamberKernel k T) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [crossoverFreeWeylStrictChamberKernel_apply,crossoverFreeWeylConeChamberKernel_apply,
    Measure.map_apply (measurable_crossoverConeChamberReadout (k+1)) MeasurableSet.univ,
    preimage_univ,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem crossoverFreeWeylConeChamberKernel_eq_strictChamber {T : ℝ} (hT : 0<T) (k : ℕ)
    (P : P[k+1]) (hP : StrictMono (crossoverConeSortedLogSpectrum P.val)) :
    crossoverFreeWeylConeChamberKernel k T P =
      crossoverFreeWeylStrictChamberKernel k T (crossoverConeChamberReadout (k+1) P.val) := by
  rw [crossoverFreeWeylStrictChamberKernel_apply]
  exact crossoverFreeWeylConeChamberKernel_eq_diagonal_of_unitary_invariant hT k P hP
    (map_crossoverFreeWeylConeTerminalLaw_unitary hT k)

theorem crossoverFreeWeylConeChamberKernel_comp_strictChamber {S T : ℝ}
    (hS : 0<S) (hT : 0<T) (k : ℕ) :
    crossoverFreeWeylStrictChamberKernel k T ∘ₖ crossoverFreeWeylConeChamberKernel k S =
      crossoverFreeWeylConeChamberKernel k (S+T) := by
  let K (t : ℝ) := crossoverFreeWeylConeKernel t k
  let R (P : P[k+1]) := crossoverConeChamberReadout (k+1) P.val
  have hR : Measurable R := (measurable_crossoverConeChamberReadout (k+1)).comp measurable_subtype_coe
  ext P s hs
  rw [Kernel.comp_apply' _ _ _ hs]
  change (∫⁻ x, crossoverFreeWeylStrictChamberKernel k T x s ∂(K S).map R P) = (K (S+T)).map R P s
  rw [Kernel.lintegral_map _ hR _ ((crossoverFreeWeylStrictChamberKernel k T).measurable_coe hs),
    Kernel.map_apply' _ hR _ hs]
  change _ = crossoverFreeWeylConeKernel (S+T) k P (R ⁻¹' s)
  rw [← crossoverFreeWeylConeKernel_semigroup hS hT k,Kernel.comp_apply' _ _ _ (hR hs)]
  apply lintegral_congr_ae
  filter_upwards [ae_crossoverFreeWeylConeKernel_strictLogSpectrum hS k P] with Q hQ
  rw [← crossoverFreeWeylConeChamberKernel_eq_strictChamber hT k Q hQ]
  exact Kernel.map_apply' _ hR _ hs

theorem crossoverFreeWeylStrictChamberKernel_semigroup {S T : ℝ}
    (hS : 0<S) (hT : 0<T) (k : ℕ) :
    crossoverFreeWeylStrictChamberKernel k T ∘ₖ crossoverFreeWeylStrictChamberKernel k S =
      crossoverFreeWeylStrictChamberKernel k (S+T) := by
  ext x s hs
  rw [Kernel.comp_apply' _ _ _ hs, crossoverFreeWeylStrictChamberKernel_apply,
    crossoverFreeWeylStrictChamberKernel_apply, ← Kernel.comp_apply' _ _ _ hs,
    crossoverFreeWeylConeChamberKernel_comp_strictChamber hS hT k]

end NHBandPoisson
