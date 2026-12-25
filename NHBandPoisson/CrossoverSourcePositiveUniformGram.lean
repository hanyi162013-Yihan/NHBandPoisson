module

public import NHBandPoisson.CrossoverSourceCompactOrbitalBound
public import NHBandPoisson.CrossoverFrameNormalization
public import NHBandPoisson.CrossoverQuadraticGramPathLimit
public import NHBandPoisson.GinibreFrameMassJacobian

/-! Empirical Gram means converge to the continuum mean uniformly on
compact families of positive frame paths. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology ComplexOrder MatrixOrder

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Γ[" k "]" => C(unitInterval,Fin k→Fin k→ℂ)

def crossoverSourceGramEntryPath {k : ℕ} (i j : Fin k) (p : Γ[k]) : C(unitInterval,ℂ) :=
  ⟨fun t ↦ p t i j,(continuous_apply j).comp ((continuous_apply i).comp p.continuous)⟩

theorem continuous_crossoverSourceGramEntryPath {k : ℕ} (i j : Fin k) :
    Continuous (crossoverSourceGramEntryPath i j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_eval)

def crossoverSourceContinuousGramAverage {k : ℕ} (p : Γ[k]) : M[k] :=
  crossoverMatrixPathIntegral (fun s ↦ p (projIcc (0:ℝ) 1 zero_le_one s))

theorem continuous_crossoverSourceContinuousGramAverage (k : ℕ) :
    Continuous (crossoverSourceContinuousGramAverage : Γ[k] → M[k]) := by
  apply continuous_matrix
  intro i j
  exact continuous_crossoverSourcePathIntegral.comp (continuous_crossoverSourceGramEntryPath i j)

theorem crossoverSourceContinuousGramAverage_posDef {k : ℕ} (p : Γ[k])
    (hp : ∀ t, Matrix.PosDef (p t : M[k])) : (crossoverSourceContinuousGramAverage p).PosDef := by
  apply crossoverMatrixPathIntegral_posDef
  · exact (p.continuous.comp continuous_projIcc).continuousOn
  · exact fun s _ ↦ hp _

def crossoverSourceGridGramAverage {k : ℕ} (l : ℕ) (p : Γ[k]) : M[k] :=
  ginibreCycleMean l (fun i ↦ p (crossoverGridEndpoint l i.castSucc))

theorem crossoverSourceGridGramAverage_posDef {k : ℕ} (l : ℕ) (p : Γ[k])
    (hp : ∀ t, Matrix.PosDef (p t : M[k])) : (crossoverSourceGridGramAverage l p).PosDef := by
  unfold crossoverSourceGridGramAverage ginibreCycleMean
  apply (Matrix.posDef_sum Finset.univ_nonempty (fun i _ ↦ hp _)).smul
  exact inv_pos.mpr (by positivity)

theorem crossoverSourceGridGramAverage_closedState {k l : ℕ}
    (u : GinibreHermitianComponent k → RingIncrements (l+1)) :
    crossoverSourceGridGramAverage l (crossoverQuadraticGramPath k (crossoverClosedTangentStatePath k l u)) =
      ginibreFrameMeanMass l (ginibreFrameAnchoredPrefix u) := by
  unfold crossoverSourceGridGramAverage ginibreFrameMeanMass
  congr 1
  funext i
  exact crossoverQuadraticGramPath_closedTangentState_at_grid k l u i

set_option maxHeartbeats 2900000 in
theorem eventually_norm_crossoverSourceGridGramAverage_sub_le_on_compact {k : ℕ}
    (K : Set Γ[k]) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p ∈ K,
      ‖crossoverSourceGridGramAverage l p-crossoverSourceContinuousGramAverage p‖ ≤ ε := by
  let r := ε/(k+1:ℝ)
  have hr : 0 < r := div_pos hε (by positivity)
  have hEntry (i j : Fin k) : ∀ᶠ l in atTop, ∀ p ∈ K,
      ‖crossoverSourceGridAverage l (crossoverSourceGramEntryPath i j p) -
        crossoverSourcePathIntegral (crossoverSourceGramEntryPath i j p)‖ ≤ r := by
    have h := eventually_norm_crossoverSourceGridAverage_sub_le_on_compact
      ((crossoverSourceGramEntryPath i j) '' K) (hK.image (continuous_crossoverSourceGramEntryPath i j)) hr
    exact h.mono fun _ hl _ hp ↦ hl _ (mem_image_of_mem _ hp)
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hEntry i j] with l hL p hp
  have h (i j : Fin k) : ‖(crossoverSourceGridGramAverage l p-crossoverSourceContinuousGramAverage p) i j‖ ≤ r := by
    have he : (crossoverSourceGridGramAverage l p) i j =
        crossoverSourceGridAverage l (crossoverSourceGramEntryPath i j p) := by
      unfold crossoverSourceGridGramAverage ginibreCycleMean crossoverSourceGridAverage
      have hCast : (((l+1:ℕ):ℝ):ℂ) = (l+1:ℂ) := by push_cast; rfl
      rw [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,hCast,div_eq_mul_inv,mul_comm]
      congr 1
      exact Matrix.sum_apply _ _ _ _
    rw [Matrix.sub_apply,he]
    exact hL i j p hp
  refine (norm_ginibreL2Operator_le_card_mul_entry _ hr.le h).trans ?_
  have hn : (k:ℝ) ≤ k+1 := le_add_of_nonneg_right zero_le_one
  refine (mul_le_mul_of_nonneg_right hn hr.le).trans_eq ?_
  unfold r
  field_simp

end NHBandPoisson
