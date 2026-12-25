module

public import NHBandPoisson.CrossoverCompactCoupledStepEnergy
public import NHBandPoisson.GinibreSpectralHeatLogMoments

/-! The standardized chart discards only a second-order amount of
one-step heat mass, so the first-order density correction integrates to zero. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "H[" k "]" => complexUnitaryHaar (Fin k)

theorem exists_crossoverCompactHeatChart_tail_le (k : ℕ) (hk : 0<k) {r : ℝ} (hr : 0<r) :
    ∃ T C : ℝ,0<T ∧ 0<C ∧ ∀ {t : ℝ},0<t → t≤T →
      let A := {x : Fin k×Fin k→ℝ | t*(∑ p,x p^2)<r}
      let e := ginibreHermitianCoordinateExp ∘ crossoverCompactHeatCoordinates t
      let η := H[k].withDensity (ginibreSpectralHeatKernel k t)
      η ((e '' A)ᶜ)≤ENNReal.ofReal (C*t^2) := by
  let s := Real.sqrt r/(2*((k:ℝ)+1))
  have hs : 0<s := div_pos (Real.sqrt_pos.2 hr) (by positivity)
  obtain ⟨ε,ζ,hε,_,_,_,hHerm,hLog,_,hZ,_⟩ := exists_ginibreSpectralHeatLog_moments k hk 1 s zero_lt_one hs
  obtain ⟨T,B,hT,hB,hEnergy⟩ := exists_lintegral_crossoverCompactHeatStep_energy_sq_le k hk
  refine ⟨T,B/ε^2,hT,div_pos hB (sq_pos_of_pos hε),?_⟩
  intro t ht htT A e η
  have hSq (u : G[k]) : ginibreHilbertSchmidtSq (ζ u)<r := by
    have hK : (k:ℝ)*‖ζ u‖≤Real.sqrt r/2 := by
      have h := (le_div_iff₀ (show 0<2*((k:ℝ)+1) by positivity)).mp (hZ u)
      nlinarith only [h,norm_nonneg (ζ u)]
    refine (ginibreHilbertSchmidtSq_le_operator (ζ u)).trans_lt ?_
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hK 2
    rw [mul_pow,div_pow,Real.sq_sqrt hr.le] at h
    linarith only [h,hr]
  have hIncl : {u : G[k] | ginibreAngularStepEnergy u<ε} ⊆ e '' A := by
    intro u hu
    let y := ginibreHermitianCoordinateReadout k (ζ u)
    obtain ⟨x,hx⟩ := (bijective_crossoverCompactHeatCoordinates (k:=k) ht).2 y
    have hh : ginibreHermitianCoordinateMap k (crossoverCompactHeatCoordinates t x)=ζ u := by
      rw [hx]
      exact ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hHerm u)
    refine ⟨x,?_,?_⟩
    · have h := ginibreHilbertSchmidtSq_crossoverCompactHeatCoordinates ht x
      rw [hh] at h
      change t*(∑ p,x p^2)<r
      rw [← h]
      exact hSq u
    · apply Subtype.ext
      change (ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t x)).val=u.val
      rw [ginibreHermitianCoordinateExp_val,ginibreCoordinateImaginaryMatrix_apply,hh]
      exact (hLog u hu).2
  let F (u : G[k]) := ENNReal.ofReal ((ginibreAngularStepEnergy u)^2)
  have hF : Measurable F := (measurable_ginibreAngularStepEnergy.pow_const 2).ennreal_ofReal
  have hSub : (e '' A)ᶜ⊆{u : G[k] | ENNReal.ofReal (ε^2)≤F u} := by
    intro u hu
    have h : ε≤ginibreAngularStepEnergy u := not_lt.mp fun hu' ↦ hu (hIncl (show
      u∈{v : G[k] | ginibreAngularStepEnergy v<ε} from hu'))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le h 2)
  refine (measure_mono hSub).trans ((meas_ge_le_lintegral_div (μ:=η) hF.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (hEnergy t ht htT) _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
  congr 1
  ring

end NHBandPoisson
