module

public import NHBandPoisson.CrossoverMicroscopicSchurFubini

/-! The unbounded microscopic Schur coordinate can be the outer
integral, with the exact constant normalization after rescaling. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))
local notation "R" => (J→M)
local notation "Y" => (J→ComplexUnitary F)
local notation "B" => FlagLowerEntry (k+1)
local notation "T" => B→ℂ

set_option maxHeartbeats 5000000 in
theorem ginibreCanonicalShiftedSchurIntegral_microscopic_fubini
    (P : Measure Ω) [SFinite P] (a : ℂ) (d : F→ℂ)
    {W : ℝ} (hW : 0<W) (x : Ω→X) (r : Ω→R) (y : Ω→Y) (w : Ω→ℂ)
    :
    let σ := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F) := a+(σ:ℂ)*d i
    let q (p : Ω×T) :=
      w p.1*ginibreCanonicalShiftedSchurIntegrand a z W (x p.1) (r p.1) (y p.1) p.2
    Measurable q → Integrable q (P.prod volume) →
    let f (p : Ω×T) := q (p.1,σ • p.2)
    Integrable f (P.prod volume) ∧
    Integrable (fun u ↦ ∫ v,f (v,u) ∂P) ∧
    (∫ v,w v*ginibreCanonicalShiftedSchurIntegral a z W (x v) (r v) (y v) ∂P)=
      ((Real.pi:ℂ)⁻¹)^Fintype.card B*(∫ u,∫ v,f (v,u) ∂P) := by
  intro σ z q hq hI f
  let s := Real.sqrt ((l+1:ℝ)*W)
  have hs : 0<s := Real.sqrt_pos.mpr (mul_pos (by positivity) hW)
  let c := ((Real.pi:ℂ)⁻¹)^Fintype.card B
  let L (v : Ω) := w v*ginibreCanonicalShiftedSchurIntegral a z W (x v) (r v) (y v)
  have hL (v : Ω) : L v=c*(∫ u,q (v,s⁻¹ • u)) := by
    let j (u : T) := ginibreCanonicalShiftedSchurIntegrand a z W (x v) (r v) (y v) ((σ:ℂ) • u)
    have hEq : ginibreCanonicalShiftedSchurIntegral a z W (x v) (r v) (y v)=c*(∫ u,j u) :=
      ginibreCanonicalShiftedSchurIntegral_eq_microscopic a d hW (x v) (r v) (y v)
    have hProd : (∫ u,q (v,s⁻¹ • u))=w v*(∫ u,j u) := by
      change (∫ u,w v*j u)=_
      exact integral_const_mul _ _
    change w v*ginibreCanonicalShiftedSchurIntegral a z W (x v) (r v) (y v)=_
    rw [hEq,hProd,mul_left_comm (w v)]
  exact integrable_and_integral_schur_prod_rescaled P q hq hI hs L c hL

end NHBandPoisson
