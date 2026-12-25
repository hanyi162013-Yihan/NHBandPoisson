module

public import NHBandPoisson.CrossoverBulkCompactChartData

/-! The selected bulk decoder can be extended on a smaller angular
chart with prescribed global bounds for the finite Haar transport. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => J[l]×(Fin k×Fin k)→ℝ

set_option maxHeartbeats 6500000 in
theorem CrossoverBulkCompactChartData.exists_small_extension_for_Haar
    {k : ℕ} {l : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,(J[l n]→G[k])→V[k,l n]}
    {q : ℕ→ℝ} {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (h : CrossoverBulkCompactChartData k l q δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n, Measurable (Z n)) {R S : ℝ} (hR : 0<R) (hS : 0<S) :
    ∃ (e : ℝ) (ζ₀ : G[k]→M[k]) (Z₀ : ∀ n,(J[l n]→G[k])→V[k,l n]),
      0<e ∧ e≤δ ∧ Measurable ζ₀ ∧ (∀ n, Measurable (Z₀ n)) ∧
      (∀ u, (ζ₀ u).IsHermitian ∧ ‖ζ₀ u‖≤S) ∧
      (∀ u, ginibreAngularStepEnergy u<e →
        ζ₀ u=ζ u ∧ ginibreMatrixExponential (Complex.I • ζ₀ u)=u.val) ∧
      (∀ n u, (∀ i, ginibreAngularStepEnergy (u i)<e) → Z₀ n u=Z n u) ∧
      (∀ n u i, ‖ginibreCyclicCoordinateMatrix (Z₀ n u) i‖≤R) ∧
      (∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicCoordinateTransfer p a (1-a) (Z₀ n u)=ginibreCyclicCoordinateEncode (ζ₀ ∘ u)) ∧
      (∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight (q n)
        ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (Z₀ n u))=ζ₀ ∘ u) ∧
      (∃ m C : ℝ,0≤m ∧ m<1 ∧ 0<C ∧ ∀ n (u : J[l n]→G[k]) i,
        ‖ginibreCyclicCoordinateMatrix (Z₀ n u) i‖≤C*ginibreGeometricMemory (finRotate (l n+1)).symm m
          (fun j ↦ ‖ζ₀ (u j)‖) i) := by
  obtain ⟨m,A,hm₀,hm,hA,hMem⟩ := h.memory_bound
  obtain ⟨d,hd,_,hHermProd,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let r := min R (d/(2*D))
  have hr : 0<r := lt_min hR (div_pos hd (by positivity))
  obtain ⟨a,ha,haδ,hRadii⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    k l ζ Z hδ hr hm₀ hm hA h.log_near hMem
  obtain ⟨e,_,η,he,hea,_,_,_,hHerm,hLog,_,_,hNorm⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) ha hS
  let cut : Set G[k] := {u | ginibreAngularStepEnergy u<e}
  let p (u : G[k]) := cut.piecewise id (fun _ ↦ 1) u
  have hCut : MeasurableSet cut := measurableSet_lt measurable_ginibreAngularStepEnergy measurable_const
  have hp : Measurable p := measurable_id.piecewise hCut measurable_const
  have hSmall (u : G[k]) : ginibreAngularStepEnergy (p u)<e := by
    by_cases hu : u∈cut
    · rw [show p u=u from piecewise_eq_of_mem cut _ _ hu]
      exact hu
    · rw [show p u=1 from piecewise_eq_of_notMem cut _ _ hu]
      simpa only [ginibreAngularStepEnergy,OneMemClass.coe_one,sub_self,ginibreHilbertSchmidtSq,
        Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] using he
  let ζ₀ := ζ ∘ p
  let Z₀ (n : ℕ) (u : J[l n]→G[k]) := Z n (p ∘ u)
  have hH (u : G[k]) : (ζ₀ u).IsHermitian ∧ ‖ζ₀ u‖≤S := by
    have hEq : ζ₀ u=η (p u) :=
      (h.log_near _ ((hSmall u).trans_le (hea.trans haδ))).trans ((hLog _ (hSmall u)).1.symm)
    rw [hEq]
    exact ⟨hHerm _,hNorm _⟩
  have hBound (n : ℕ) (u : J[l n]→G[k]) (i : J[l n]) :
      ‖ginibreCyclicCoordinateMatrix (Z₀ n u) i‖≤r :=
    hRadii n (p ∘ u) (fun j ↦ (hSmall (u j)).trans_le hea) i
  have hTr (n : ℕ) (u : J[l n]→G[k]) := h.coordinate_transfer n (p ∘ u)
  refine ⟨e,ζ₀,Z₀,he,hea.trans haδ,hζ.comp hp,
    fun n ↦ (hZ n).comp (measurable_pi_iff.mpr fun i ↦ hp.comp (measurable_pi_apply i)),
    hH,?_,?_,fun n u i ↦ (hBound n u i).trans (min_le_left _ _),hTr,?_,⟨m,A,hm₀,hm,hA,fun n u i ↦ hMem n (p ∘ u) i⟩⟩
  · intro u hu
    have hp' : p u=u := piecewise_eq_of_mem cut _ _ hu
    change ζ (p u)=ζ u ∧ ginibreMatrixExponential (Complex.I • ζ (p u))=u.val
    rw [hp',h.log_near _ (hu.trans_le (hea.trans haδ)),← (hLog _ hu).1]
    exact ⟨rfl,(hLog _ hu).2⟩
  · intro n u hu
    exact congrArg (Z n) (funext fun i ↦ show p (u i)=u i from piecewise_eq_of_mem cut id _ (hu i))
  · intro n u pred β
    let ξ := ginibreCyclicCoordinateMatrix (Z₀ n u)
    have hScaled {c : ℝ} (hc : |c|≤D) (i : J[l n]) : ‖c • ξ i‖<d := by
      calc
        _ = |c| * ‖ξ i‖ := by rw [norm_smul,Real.norm_eq_abs]
        _ ≤ D*(d/(2*D)) := mul_le_mul hc ((hBound n u i).trans (min_le_right _ _))
          (norm_nonneg _) hD₀.le
        _ = d/2 := by field_simp
        _ < d := half_lt_self hd
    obtain ⟨hβ,hβ'⟩ := hWeights (q n) (hq n)
    have hξ (i : J[l n]) : (ξ i).IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix _ _
    have hProd (i : J[l n]) : (ginibreCyclicIncrementTransfer pred β (1-β) ξ i).IsHermitian :=
      hHermProd _ _ ((hξ (pred i)).smul (IsSelfAdjoint.all β)) ((hξ i).smul (IsSelfAdjoint.all (1-β)))
        (hScaled hβ _) (hScaled hβ' _)
    exact ginibreCyclicIncrementTransfer_eq_of_coordinate_eq pred β (1-β) (Z₀ n u) (ζ₀ ∘ u)
      (fun i ↦ (hH (u i)).1) hProd (hTr n u)

end NHBandPoisson
