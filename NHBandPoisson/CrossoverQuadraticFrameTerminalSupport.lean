module

public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The positive quadratic path remains pinned at the terminal
identity after the full fixed-rank continuum limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "U[" k "," l "]" => GinibreHermitianComponent k→RingIncrements (l+1)

theorem isClosed_crossoverQuadraticFrameTerminalIdentity (k : ℕ) :
    IsClosed {x : X[k] | x.1 1=0 ∧ x.2 1=(1:M[k])} :=
  (isClosed_eq ((continuous_eval_const (1:unitInterval)).comp continuous_fst) continuous_const).inter
    (isClosed_eq ((continuous_eval_const (1:unitInterval)).comp continuous_snd) continuous_const)

theorem crossoverClosedTangentStatePath_terminalIdentity (k l : ℕ) (x : U[k,l]) :
    (crossoverClosedTangentStatePath k l x).1 1=0 ∧
      (crossoverClosedTangentStatePath k l x).2 1=(1:M[k]) := by
  constructor
  · exact crossoverClosedTangentLogPath_one k l x
  · change crossoverClosedTangentPrefixPath k l x 1=(1:M[k])
    rw [← crossoverGridEndpoint_last_eq_one l]
    exact crossoverClosedTangentPrefixPath_at_last k l x

theorem ae_crossoverQuadraticFramePathMeasure_terminalIdentity (k l : ℕ) (q W : ℝ)
    (h : ginibreFrameQuadraticTangentMeasure k l q W univ<⊤) :
    ∀ᵐ x ∂(crossoverQuadraticFramePathMeasure k l q W h:Measure X[k+1]),
      x.1 1=0 ∧ x.2 1=(1:M[k+1]) := by
  change ∀ᵐ x ∂((crossoverQuadraticFrameArrayMeasure k l q W h:Measure U[k+1,l]).map
    (crossoverClosedTangentStatePath (k+1) l)),x.1 1=0 ∧ x.2 1=(1:M[k+1])
  apply (ae_map_iff (measurable_crossoverClosedTangentStatePath (k+1) l).aemeasurable
    (isClosed_crossoverQuadraticFrameTerminalIdentity (k+1)).measurableSet).mpr
  exact ae_of_all _ (crossoverClosedTangentStatePath_terminalIdentity (k+1) l)

set_option maxHeartbeats 6900000 in
theorem ae_limit_crossoverQuadraticFramePathMeasure_terminalIdentity
    (k : ℕ) (l : ℕ→ℕ) (q W : ℕ→ℝ)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤)
    {A : FiniteMeasure X[k+1]}
    (hWeak : Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n))
      atTop (𝓝 A)) :
    ∀ᵐ x ∂(A:Measure X[k+1]),x.1 1=0 ∧ x.2 1=(1:M[k+1]) := by
  let Q (n : ℕ) := crossoverQuadraticFramePathMeasure k (l n) (q n) (W n) (hFin n)
  let S := {x : X[k+1] | x.1 1=0 ∧ x.2 1=(1:M[k+1])}
  have hS : IsClosed S := isClosed_crossoverQuadraticFrameTerminalIdentity (k+1)
  have hQ (n : ℕ) : (Q n:Measure X[k+1]) S=(Q n:Measure X[k+1]) univ := by
    have hNull : (Q n:Measure X[k+1]) Sᶜ=0 :=
      ae_iff.mp (ae_crossoverQuadraticFramePathMeasure_terminalIdentity k (l n) (q n) (W n) (hFin n))
    rw [← measure_add_measure_compl hS.measurableSet,hNull,add_zero]
  have hLim : Tendsto (fun n ↦ (Q n:Measure X[k+1]) S) atTop (𝓝 ((A:Measure X[k+1]) univ)) := by
    have h : Tendsto (fun n ↦ (Q n:Measure X[k+1]) univ) atTop (𝓝 ((A:Measure X[k+1]) univ)) := by
      simpa only [Function.comp_def,FiniteMeasure.ennreal_mass,Q] using
        ENNReal.continuous_coe.continuousAt.tendsto.comp hWeak.mass
    exact h.congr fun n ↦ (hQ n).symm
  have hLe := FiniteMeasure.limsup_measure_closed_le_of_tendsto hWeak hS
  change (atTop.limsup (fun n ↦ (Q n:Measure X[k+1]) S))≤(A:Measure X[k+1]) S at hLe
  rw [hLim.limsup_eq] at hLe
  have hEq : (A:Measure X[k+1]) S=(A:Measure X[k+1]) univ :=
    le_antisymm (measure_mono (Set.subset_univ S)) hLe
  apply ae_iff.mpr
  change (A:Measure X[k+1]) Sᶜ=0
  rw [measure_compl hS.measurableSet (measure_ne_top _ _),hEq,tsub_self]

end NHBandPoisson
