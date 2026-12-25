module

public import NHBandPoisson.CrossoverBulkCompactTraceKernel
public import NHBandPoisson.CrossoverBulkTraceProbability

/-! Each term in the exact compact trace readout is integrable once
the finite collection of empirical lag traces is integrable. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Fin.CommRing Fin.IntCast

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

set_option maxHeartbeats 3900000 in
theorem integrable_crossoverBulkPhysicalCompactTrace_of_lags
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℂ) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det)
    (R V Y : Ω→J→M) (A B : Ω→J→Block)
    (hY : ∀ x i,(Y x i).IsHermitian)
    (hI : ∀ j,Integrable (fun x ↦ crossoverBulkCompactTraceLag (Y x) j) μ) :
    Integrable (fun x ↦ crossoverBulkPhysicalCompactTrace a (R x) (V x) (Y x) (A x) (B x)) μ := by
  let Q (c : Fin 9) (x : Ω) := crossoverBulkCompactTraceSingleReadout a (Y x) c
  let P (c d : Fin 9) (j : J) (x : Ω) := crossoverBulkCompactTracePairReadout a (Y x) c d j
  have hQ (c : Fin 9) : Integrable (Q c) μ := by
    unfold Q crossoverBulkCompactTraceSingleReadout
    exact (((hI 0).const_mul _).sub ((hI 1).const_mul _)).const_mul _
  have hP (c d : Fin 9) (j : J) : Integrable (P c d j) μ := by
    unfold P crossoverBulkCompactTracePairReadout
    exact (integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦
      (hI (j+(crossoverBulkCompactTraceOffset v-crossoverBulkCompactTraceOffset u))).const_mul _).const_mul _
  let F (x : Ω) := ∑ c,crossoverRankOneRegularSingleTraceCoefficient l a c*Q c x
  let G (x : Ω) := ∑ c,∑ d,∑ j : J,crossoverRankOneRegularTraceLagCoefficient l a c d j*P c d j x
  have hF : Integrable F μ := integrable_finsetSum _ fun c _ ↦ (hQ c).const_mul _
  have hG : Integrable G μ := integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦
    integrable_finsetSum _ fun j _ ↦ (hP c d j).const_mul _
  exact (hF.sub (hG.div_const 2)).congr (ae_of_all _ fun x ↦
    (crossoverBulkPhysicalCompactTrace_eq_traceLag a hA (R x) (V x) (Y x) (A x) (B x) (hY x)).symm)

end NHBandPoisson
