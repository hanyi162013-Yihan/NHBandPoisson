module

public import NHBandPoisson.CrossoverSourceCompactDeterminantWinding
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.CrossoverClosedTangentStatePath
public import NHBandPoisson.GinibreAngularTracePhase

/-! The accumulated Hermitian traces give the lifted determinant angle
of every closed decoded compact chart. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

def crossoverSourceCompactDecodedTraceAngle {k l : ℕ} (X : V[k,l]) : C(unitInterval,ℝ) :=
  ⟨fun t ↦ ∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (t:ℝ) i*
    (ginibreCyclicCoordinateMatrix X i).trace.re,
    continuous_finsetSum _ fun i _ ↦
      ((continuous_quadraticRingPrefixWeight (l+1) i).comp continuous_subtype_val).mul_const _⟩

theorem crossoverSourceCompactDecodedTraceAngle_at_grid {k l : ℕ} (X : V[k,l]) (j : Fin (l+2)) :
    crossoverSourceCompactDecodedTraceAngle X (crossoverGridEndpoint l j)=
      ∑ i : Fin (l+1),if i.val<j.val then (ginibreCyclicCoordinateMatrix X i).trace.re else 0 := by
  change (∑ i : Fin (l+1),quadraticRingPrefixWeight (l+1) (crossoverGridEndpoint l j:ℝ) i*
    (ginibreCyclicCoordinateMatrix X i).trace.re)=_
  simp only [quadraticRingPrefixWeight_at_grid_endpoint,ite_mul,one_mul,zero_mul]

theorem crossoverSourceCompactDecodedTraceAngle_zero {k l : ℕ} (X : V[k,l]) :
    crossoverSourceCompactDecodedTraceAngle X 0=0 := by
  have h : crossoverGridEndpoint l 0=0 := by
    apply Subtype.ext
    simp [crossoverGridEndpoint]
  rw [← h,crossoverSourceCompactDecodedTraceAngle_at_grid]
  simp

theorem crossoverSourceCompactDecodedTraceAngle_one {k l : ℕ} (X : V[k,l]) :
    crossoverSourceCompactDecodedTraceAngle X 1=∑ i : Fin (l+1),(ginibreCyclicCoordinateMatrix X i).trace.re := by
  rw [← crossoverGridEndpoint_last_eq_one l,crossoverSourceCompactDecodedTraceAngle_at_grid]
  apply Finset.sum_congr rfl
  intro i _
  exact ite_eq_left i.isLt

set_option maxHeartbeats 7000000 in
theorem crossoverSourceCompactDecodedTraceAngle_at_grid_det {k l : ℕ} (X : V[k,l]) (j : Fin (l+2)) :
    Complex.exp ((crossoverSourceCompactDecodedTraceAngle X (crossoverGridEndpoint l j):ℂ)*Complex.I)=
      (ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements X) 0 j.val).val.det := by
  let e : G[k]→*ℂ := Circle.coeHom.comp ginibreUnitaryDeterminantCircle
  let ξ i := ginibreCyclicCoordinateMatrix X i
  let γ := crossoverCompactDecodedChartIncrements X
  let hJ : j.val≤l+1 := Nat.le_of_lt_succ j.isLt
  have hEntry (i : Fin (l+1)) : e (γ i)=Complex.exp (((ξ i).trace.re:ℂ)*Complex.I) := by
    change (NormedSpace.exp (Complex.I • ξ i)).det=_
    rw [det_exp_I_smul_ginibreHermitian_eq_circle _ (isHermitian_ginibreCyclicCoordinateMatrix X i),
      Circle.coe_exp]
  have hSum : (∑ i : Fin j.val,(ξ (Fin.castLE hJ i)).trace.re)=
      ∑ i : Fin (l+1),if i.val<j.val then (ξ i).trace.re else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ Fin.castLE hJ i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · intro i _ e _ h
      exact Fin.ext (congrArg (fun j : Fin (l+1) ↦ j.val) h)
    · intro i hi
      exact ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,Fin.ext rfl⟩
    · intro i _
      rfl
  change _=e (ginibreGroupIntervalProduct γ 0 j.val)
  rw [ginibreGroupIntervalProduct_prefix γ hJ,ginibreOrderedFinProduct,
    map_list_prod,List.map_ofFn,List.prod_ofFn]
  simp_rw [Function.comp_apply,hEntry]
  rw [crossoverSourceCompactDecodedTraceAngle_at_grid,← hSum,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]

def crossoverSourceCompactDecodedTraceLoop {k l : ℕ} (X : V[k,l])
    (hc : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) :
    CrossoverSourceCircleLoop := by
  let θ := crossoverSourceCompactDecodedTraceAngle X
  let f : C(unitInterval,ℂ) := ⟨fun t ↦ Complex.exp ((θ t:ℂ)*Complex.I),
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp θ.continuous).mul_const _)⟩
  refine ⟨f,?_,?_,?_⟩
  · change Complex.exp ((θ 0:ℂ)*Complex.I)=1
    rw [show θ 0=0 from crossoverSourceCompactDecodedTraceAngle_zero X]
    simp
  · have h := crossoverSourceCompactDecodedTraceAngle_at_grid_det X (Fin.last (l+1))
    rw [crossoverGridEndpoint_last_eq_one] at h
    change Complex.exp ((θ 1:ℂ)*Complex.I)=1
    have hF : ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements X) 0 (l+1) =
        ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X) := by
      rw [ginibreGroupIntervalProduct_prefix _ (le_rfl : l+1≤l+1)]
      congr 1
    change Complex.exp ((θ 1:ℂ)*Complex.I)=
      (ginibreGroupIntervalProduct (crossoverCompactDecodedChartIncrements X) 0 (l+1)).val.det at h
    rw [hF,hc] at h
    change Complex.exp ((θ 1:ℂ)*Complex.I)=(1:M[k]).det at h
    exact h.trans Matrix.det_one
  · intro t
    change ‖Complex.exp ((θ t:ℂ)*Complex.I)‖=1
    rw [Complex.norm_exp]
    simp [Complex.mul_re]

theorem crossoverSourceCompactDecodedTraceLoop_winding {k l : ℕ} (X : V[k,l])
    (hc : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements X)=1) :
    (∑ i : Fin (l+1),(ginibreCyclicCoordinateMatrix X i).trace.re)=
      (crossoverSourceCircleLoopWinding (crossoverSourceCompactDecodedTraceLoop X hc):ℝ)*(2*Real.pi) := by
  let θ := crossoverSourceCompactDecodedTraceAngle X
  let p := crossoverSourceCompactDecodedTraceLoop X hc
  let L : C(unitInterval,ℂ) := ⟨fun t ↦ (θ t:ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp θ.continuous).mul_const _⟩
  have hL : L 0=0 ∧ Complex.exp ∘ L=p.val := by
    constructor
    · change (θ 0:ℂ)*Complex.I=0
      rw [show θ 0=0 from crossoverSourceCompactDecodedTraceAngle_zero X]
      simp
    · rfl
  obtain ⟨M,hM,hUnique⟩ := existsUnique_crossoverSourceCircleLoop_logLift p
  have hEq : crossoverSourceCircleLoopLogLift p=L :=
    (hUnique _ (crossoverSourceCircleLoopLogLift_spec p)).trans (hUnique _ hL).symm
  let m := crossoverSourceCircleLoopWinding p
  have h := (congrArg (fun f : C(unitInterval,ℂ) ↦ f 1) hEq).symm.trans
    (crossoverSourceCircleLoopWinding_spec p)
  change (θ 1:ℂ)*Complex.I=(m:ℂ)*(2*Real.pi*Complex.I) at h
  have hCast : (θ 1:ℂ)=(((m:ℝ)*(2*Real.pi):ℝ):ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    calc
      _ = (m:ℂ)*(2*Real.pi*Complex.I) := h
      _ = _ := by push_cast; ring
  have hReal : θ 1=(m:ℝ)*(2*Real.pi) := by exact_mod_cast hCast
  rw [show θ 1=_ from crossoverSourceCompactDecodedTraceAngle_one X] at hReal
  exact hReal

end NHBandPoisson
