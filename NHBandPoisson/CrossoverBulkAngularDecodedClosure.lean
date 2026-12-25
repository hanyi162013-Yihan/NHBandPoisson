module

public import NHBandPoisson.CrossoverBulkAngularDecodedLag
public import NHBandPoisson.CrossoverSourceCompactChartClosure
public import NHBandPoisson.CrossoverCompactBridgeExit

/-! The actual nonlinear decoder closes on the retained chart.
The heat law assigns asymptotically full mass to that chart. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "G" => ComplexUnitary (Fin (k+1))
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

set_option maxHeartbeats 6500000 in
theorem tendsto_measureReal_crossoverBulkAngularDecoded_notClosed
    {T qMax b C ε : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax : qMax<1)
    (hb : 0≤b) (hb' : b<1) (hC : 0≤C) (hε : 0<ε)
    (q : ℕ→ℝ) (hq : ∀ᶠ n in atTop,q n∈Icc (0:ℝ) qMax)
    (l : ℕ→ℕ) (t : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (ζ : G→M) (hHerm : ∀ u,(ζ u).IsHermitian)
    (hExp : ∀ u,ginibreAngularStepEnergy u<ε → ginibreMatrixExponential (Complex.I • ζ u)=u.val)
    {D : ℝ} (hD : 0≤D)
    (hMom : ∀ u : ℝ, 0<u → u≤1 →
      let η := (complexUnitaryHaar (Fin (k+1))).withDensity (ginibreSpectralHeatKernel (k+1) u)
      MemLp ζ 40 η ∧ eLpNorm ζ 40 η≤ENNReal.ofReal (D*Real.sqrt u))
    (Z : ∀ n,(J[l n]→G)→V[l n])
    (hTr : ∀ᶠ n in atTop,∀ x,
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer (finRotate (l n+1)).symm a (1-a) (Z n x)=ginibreCyclicCoordinateEncode (ζ ∘ x))
    (hMem : ∀ᶠ n in atTop,∀ x i,
      ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤C*
        ginibreGeometricMemory (finRotate (l n+1)).symm b (fun j ↦ ‖ζ (x j)‖) i) :
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    Tendsto (fun n ↦ (ν n).real {x | ginibreOrderedFinProduct
      (crossoverCompactDecodedChartIncrements (Z n x))≠1}) atTop (𝓝 0) := by
  intro ν
  obtain ⟨δ,hδ,hClosed⟩ := exists_crossoverSourceCompactChart_closure (k+1) hqMax₀ hqMax
  let C₀ := C/(1-b)
  let ρ n := crossoverCompactMovingLogRadius (t n)
  let r n := C₀*ρ n
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul C₀
  let A n : Set (J[l n]→G) := {x | ∃ i,ε≤ginibreAngularStepEnergy (x i)}
  let B n : Set (J[l n]→G) := {x | ∃ i,ρ n<‖ζ (x i)‖}
  have hExit : Tendsto (fun n ↦ (ν n) (A n)) atTop (𝓝 0) := by
    refine tendsto_crossoverCompactBridge_exit_zero (k+1) (TMin:=T/2) (TMax:=2*T)
      (half_pos hT) (by linarith) hε l t ht₀ ?_
    filter_upwards [hl.eventually_ge_atTop 1,hTime.eventually_const_le (half_lt_self hT),
      hTime.eventually_le_const (show T<2*T by linarith)] with n hn hlo hhi
    exact ⟨ht n,hn,hlo,hhi⟩
  have hA : Tendsto (fun n ↦ (ν n).real (A n)) atTop (𝓝 0) := by
    simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hExit
  have hB : Tendsto (fun n ↦ (ν n).real (B n)) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCompactBridge_maxLog_of_moments (k+1) hT l t ht ht₀ hTime hl ζ hD hMom
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge _ (ht n) _
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (by simpa only [add_zero] using hA.add hB)
  filter_upwards [hq,hTr,hMem,hr.eventually_le_const hδ] with n hqn htn hmn hrn
  let N : Set (J[l n]→G) := {x | ginibreOrderedFinProduct x≠1}
  have hN : (ν n).real N=0 := by
    have hn : (ν n) N=0 := ae_iff.mp (ae_ginibreSpectralHeatBridge_product_one (k+1) (t n) (l n))
    simp only [measureReal_def,hn,ENNReal.toReal_zero]
  refine (measureReal_mono (s₂:=(A n∪B n)∪N) ?_ (measure_ne_top _ _)).trans ?_
  · intro x hx
    by_contra hOut
    have hc : ginibreOrderedFinProduct x=1 := not_not.mp fun h ↦ hOut (Or.inr h)
    have hSmall (i : J[l n]) : ginibreAngularStepEnergy (x i)<ε :=
      lt_of_not_ge fun hi ↦ hOut (Or.inl (Or.inl ⟨i,hi⟩))
    have hSup (i : J[l n]) : ‖ζ (x i)‖≤ρ n :=
      le_of_not_gt fun hi ↦ hOut (Or.inl (Or.inr ⟨i,hi⟩))
    have hY (i : J[l n]) : ‖ginibreCyclicCoordinateMatrix (Z n x) i‖≤δ := by
      have hm := ginibreGeometricMemory_le_const (finRotate (l n+1)).symm hb hb'
        (fun j ↦ ‖ζ (x j)‖) (fun _ ↦ norm_nonneg _) hSup i
      exact (hmn x i).trans (((mul_le_mul_of_nonneg_left hm hC).trans_eq
        (by unfold r C₀; ring)).trans hrn)
    exact hx (hClosed (l n) (q n) hqn (Z n x) hY ζ x (fun _ ↦ hHerm _)
      (fun i ↦ hExp _ (hSmall i)) (htn x) hc)
  · exact (measureReal_union_le _ _).trans (by rw [hN,add_zero]; exact measureReal_union_le _ _)

end NHBandPoisson
