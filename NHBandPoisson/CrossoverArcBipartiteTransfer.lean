module

public import NHBandPoisson.CrossoverArcAlternatingTraceSeries
public import NHBandPoisson.CrossoverArcVolterraSolution

/-! The canonical transfer solves the bipartite equation and computes
its causal response for coefficients with jumps. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

def crossoverArcBipartiteCoefficient (r s : ℂ) (p q : ℝ→ℂ) (t : ℝ) : M :=
  crossoverArcBipartiteCoupling (r*q t) (s*p t)

def crossoverArcBipartiteTransfer (r s : ℂ) (p q : ℝ→ℂ) : ℝ→M :=
  crossoverArcVolterraSolution (crossoverArcBipartiteCoefficient r s p q)

def crossoverArcBipartiteResponse (r s : ℂ) (p q : ℝ→ℂ) : ℂ :=
  (∫ t in (0:ℝ)..1, Matrix.diagonal ![p t,q t]*crossoverArcBipartiteTransfer r s p q t).det

theorem crossoverArcBipartiteCoefficient_eq_mul (r s : ℂ) (p q : ℝ→ℂ) (t : ℝ) :
    crossoverArcBipartiteCoefficient r s p q t =
      crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossoverArcBipartiteCoefficient,crossoverArcBipartiteCoupling,Matrix.mul_diagonal]

theorem continuous_crossoverArcBipartiteCoupling_pair :
    Continuous (Function.uncurry crossoverArcBipartiteCoupling) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [crossoverArcBipartiteCoupling,Function.uncurry,continuous_fst,continuous_snd,continuous_const]

theorem crossoverArcBipartiteTransfer_regular (r s : ℂ)
    (p q : ℝ→ℂ) (hp : ∀ t,IntervalIntegrable p volume 0 t)
    (hq : ∀ t,IntervalIntegrable q volume 0 t) (hpm : Measurable p) (hqm : Measurable q)
    {S : Set ℝ}
    (hP : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt p t)
    (hQ : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt q t)
    {R : ℝ} (hR : ∀ t∈Icc 0 1, ‖crossoverArcBipartiteCoefficient r s p q t‖≤R) :
    let Φ := crossoverArcBipartiteTransfer r s p q
    Φ 0=1 ∧ ContinuousOn Φ (Icc 0 1) ∧ ∀ t∈Ioo (0:ℝ) 1 \ S,
      HasDerivAt Φ (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) t := by
  let C := crossoverArcBipartiteCoefficient r s p q
  let Φ := crossoverArcBipartiteTransfer r s p q
  have hC (t : ℝ) : IntervalIntegrable C volume 0 t :=
    intervalIntegrable_crossoverArcBipartiteCoupling _ _ ((hq t).const_mul r) ((hp t).const_mul s)
  have hCm : StronglyMeasurable C :=
    (continuous_crossoverArcBipartiteCoupling_pair.measurable.comp
      ((measurable_const.mul hqm).prodMk (measurable_const.mul hpm))).stronglyMeasurable
  have hR₀ : 0≤R := (norm_nonneg (C 0)).trans (hR 0 ⟨le_rfl,zero_le_one⟩)
  have hDeriv (t : ℝ) (ht : t∈Ioo (0:ℝ) 1 \ S) :
      HasDerivAt Φ (crossoverArcBipartiteCoupling r s*Matrix.diagonal ![p t,q t]*Φ t) t := by
    have hCt : ContinuousAt C t :=
      continuous_crossoverArcBipartiteCoupling_pair.continuousAt.comp
        ((continuousAt_const.mul (hQ t ht)).prodMk (continuousAt_const.mul (hP t ht)))
    have h := hasDerivAt_crossoverArcVolterraSolution C hC hCm hR₀ hR ht.1 hCt
    change HasDerivAt Φ (crossoverArcBipartiteCoefficient r s p q t*Φ t) t at h
    rwa [crossoverArcBipartiteCoefficient_eq_mul] at h
  exact ⟨crossoverArcVolterraSolution_zero C,
    continuousOn_crossoverArcVolterraSolution C hC hR₀ hR,hDeriv⟩

theorem crossoverArcBipartiteResponse_eq_alternatingSeries (r s : ℂ) (hrs : r*s≠0)
    (p q : ℝ→ℂ) (hp : ∀ t,IntervalIntegrable p volume 0 t)
    (hq : ∀ t,IntervalIntegrable q volume 0 t) (hpm : Measurable p) (hqm : Measurable q)
    {S : Set ℝ} (hS : S.Countable)
    (hP : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt p t)
    (hQ : ∀ t∈Ioo (0:ℝ) 1 \ S, ContinuousAt q t)
    {R : ℝ} (hR : ∀ t∈Icc 0 1, ‖crossoverArcBipartiteCoefficient r s p q t‖≤R) :
    crossoverArcBipartiteResponse r s p q =
      ∑' n : ℕ,(r*s)^n*(crossoverArcAlternatingIntegral (2*(n+1)) q p 1+
        crossoverArcAlternatingIntegral (2*(n+1)) p q 1) := by
  obtain ⟨h₀,hC,hD⟩ := crossoverArcBipartiteTransfer_regular r s p q hp hq hpm hqm hP hQ hR
  exact crossoverArcBipartiteResponse_det_eq_alternatingSeries_off_countable r s hrs p q _
    h₀ hp hq hS hC hD hR

theorem mul_crossoverArcBipartiteResponse_eq_trace (r s : ℂ) (p q : ℝ→ℂ)
    (hp : ∀ t,IntervalIntegrable p volume 0 t) (hq : ∀ t,IntervalIntegrable q volume 0 t)
    (hpm : Measurable p) (hqm : Measurable q) {S : Set ℝ} (hS : S.Countable)
    (hP : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt p t)
    (hQ : ∀ t∈Ioo (0:ℝ) 1 \ S,ContinuousAt q t)
    {R : ℝ} (hR : ∀ t∈Icc (0:ℝ) 1,‖crossoverArcBipartiteCoefficient r s p q t‖≤R) :
    r*s*crossoverArcBipartiteResponse r s p q=(crossoverArcBipartiteTransfer r s p q 1).trace-2 := by
  let Φ := crossoverArcBipartiteTransfer r s p q
  obtain ⟨h₀,hC,hD⟩ := crossoverArcBipartiteTransfer_regular r s p q hp hq hpm hqm hP hQ hR
  have hI : IntervalIntegrable (fun t ↦ Matrix.diagonal ![p t,q t]*Φ t) volume 0 1 := by
    apply (intervalIntegrable_crossoverArcBipartiteDiagonal p q (hp 1) (hq 1)).mul_continuousOn
    rwa [uIcc_of_le zero_le_one]
  exact crossoverArcBipartiteResponse_det_trace_off_countable r s p q Φ h₀ hS hC hD hI

end NHBandPoisson
