module

public import NHBandPoisson.GinibreHeatStepMoments
public import NHBandPoisson.GinibreClippedLogNorm
public import NHBandPoisson.GinibreBridgeLogSymmetry

/-! The clipped Hermitian logarithm has symmetric step law and
Brownian Lp scaling for each fixed positive integer order. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "U[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

theorem exists_ginibreSpectralHeatLog_moments (k : ℕ) (hk : 0<k)
    (δ s : ℝ) (hδ : 0<δ) (hs : 0<s) :
    ∃ (ε : ℝ) (ζ : U[k] → M[k]), 0<ε ∧ ε≤δ ∧
      Measurable ζ ∧ (∀ u, ζ u⁻¹=-ζ u) ∧ (∀ u, (ζ u).IsHermitian) ∧
      (∀ u, ginibreAngularStepEnergy u<ε →
        ζ u=ginibreHermitianLogNear u.val ∧ ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧ (∀ u, ‖ζ u‖≤s) ∧
      ∀ j : ℕ, 0<j → ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → t≤1 →
        let η := (H[k]).withDensity (ginibreSpectralHeatKernel k t)
        let ρ := η.map ζ
        MeasurePreserving (fun z : M[k] ↦ -z) ρ ρ ∧
        MemLp ζ (j:ℝ≥0∞) η ∧ eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t) := by
  obtain ⟨R,hR,hStep⟩ := exists_ginibreSpectralHeatStep_clipped_moments_le k hk
  obtain ⟨ε,B,ζ,hε,hεR,hB,hζ,hOdd,hHerm,hExp,hZero,hNorm,hCut⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) (lt_min hR hδ) hs
  refine ⟨ε,ζ,hε,hεR.trans (min_le_right _ _),hζ,hOdd,hHerm,hExp,hZero,hCut,fun j hj ↦ ?_⟩
  obtain ⟨A,hA,hMomentBound⟩ := hStep j
  let C := (B^j*A)^(1/(j:ℝ))
  have hJ : 0<(j:ℝ) := by exact_mod_cast hj
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro t ht ht₁ η ρ
  let E := ginibreAngularStepEnergy (k:=k)
  let S : Set U[k] := {u | E u<ε}
  let h (u : U[k]) := ENNReal.ofReal ((E u)^((j:ℝ)/2))
  have hS : MeasurableSet S := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hP (u : U[k]) : ‖ζ u‖ₑ^(j:ℝ) ≤ ENNReal.ofReal (B^j)*S.indicator h u := by
    have hz : ‖ζ u‖ₑ^(j:ℝ) = ENNReal.ofReal (‖ζ u‖^j) := by
      rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),Real.rpow_natCast]
    rw [hz]
    by_cases hu : u∈S
    · rw [indicator_of_mem hu,← ENNReal.ofReal_mul (by positivity : 0≤B^j)]
      apply ENNReal.ofReal_le_ofReal
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hNorm u) j
      have hPow : (Real.sqrt (E u))^j = (E u)^((j:ℝ)/2) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast ((E u)^(1/2:ℝ)) j,
          ← Real.rpow_mul (ginibreAngularStepEnergy_nonneg u)]
        congr 1
        ring
      rw [mul_pow,hPow] at hh
      exact hh
    · rw [indicator_of_notMem hu,mul_zero,hZero u (le_of_not_gt hu),norm_zero,zero_pow hj.ne',
        ENNReal.ofReal_zero]
  have hMoment : (∫⁻ u, ‖ζ u‖ₑ^(j:ℝ) ∂η) ≤ ENNReal.ofReal (B^j*A*t^((j:ℝ)/2)) := by
    calc
      _ ≤ ∫⁻ u, ENNReal.ofReal (B^j)*S.indicator h u ∂η := lintegral_mono hP
      _ = ENNReal.ofReal (B^j)*∫⁻ u in S, h u ∂η := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hS]
      _ ≤ ENNReal.ofReal (B^j)*ENNReal.ofReal (A*t^((j:ℝ)/2)) :=
        mul_le_mul' le_rfl (hMomentBound t ht ht₁ ε (hεR.trans (min_le_left _ _)))
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity : 0≤B^j)]; ring_nf
  have hAS : AEStronglyMeasurable ζ η := by
    let : TopologicalSpace.PseudoMetrizableSpace (M[k]) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin k → Fin k → ℂ))
    let : SecondCountableTopology (M[k]) :=
      inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
    exact hζ.aestronglyMeasurable
  have hLp : eLpNorm ζ (j:ℝ≥0∞) η≤ENNReal.ofReal (C*Real.sqrt t) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hj.ne')
      (ENNReal.natCast_ne_top _) hAS,ENNReal.toReal_natCast]
    refine (ENNReal.rpow_le_rpow hMoment (by positivity : 0≤1/(j:ℝ))).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul ht.le,Real.sqrt_eq_rpow]
    unfold C
    congr 2
    field_simp
  have hMem : MemLp ζ (j:ℝ≥0∞) η := hLp.trans_lt ENNReal.ofReal_lt_top
  exact ⟨measurePreserving_ginibreStepLog_neg (measurable_ginibreSpectralHeatKernel k t)
    (ginibreSpectralHeatKernel_inv t ht) ζ hζ hOdd,hMem,hLp⟩

end NHBandPoisson
