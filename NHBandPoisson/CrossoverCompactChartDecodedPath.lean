module

public import NHBandPoisson.CrossoverCompactBridgeChartError
public import NHBandPoisson.CrossoverCompactGaugeConvergence
public import NHBandPoisson.GinibreClippedLogNorm

/-! The physical compact chart and its pinned heat reference give the
same macroscopic interpolated paths under the original increment law. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

theorem isHermitian_ginibreCyclicCoordinateMatrix {k l : ℕ} (X : V[k,l]) (i : Fin (l+1)) :
    (ginibreCyclicCoordinateMatrix X i).IsHermitian := by
  rw [ginibreCyclicCoordinateMatrix,ginibreHermitianCoordinateMap_apply]
  exact isHermitian_ginibreHermitianRealCoordinates _

def crossoverCompactDecodedChartIncrements {k l : ℕ} (X : V[k,l]) : Fin (l+1)→G[k] :=
  fun i ↦ ginibreHermitianExponential (ginibreCyclicCoordinateMatrix X i) (isHermitian_ginibreCyclicCoordinateMatrix X i)

theorem measurable_crossoverCompactDecodedChartIncrements {k l : ℕ} :
    Measurable (crossoverCompactDecodedChartIncrements (k:=k) (l:=l)) := by
  apply measurable_pi_iff.mpr
  intro i
  apply Measurable.subtype_mk
  let : BorelSpace M[k] := inferInstanceAs (BorelSpace (Fin k→Fin k→ℂ))
  have hExp : Continuous (fun Y : M[k] ↦ ginibreMatrixExponential (Complex.I • Y)) :=
    (show Continuous (ginibreMatrixExponential (k:=k)) from NormedSpace.exp_continuous).comp
      (continuous_const_smul Complex.I)
  exact hExp.measurable.comp (((ginibreHermitianCoordinateMap k).continuous.comp
    (ginibreAngularCoordinateSlice k i).continuous).measurable)

set_option maxHeartbeats 9500000 in
theorem tendsto_crossoverCompactDecodedChart_pathError_zero
    (k : ℕ) (hk : 0<k) {T qMax m A ε : ℝ} (hT : 0<T)
    (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1) (hm₀ : 0≤m) (hm : m<1) (hA : 0<A) (hε : 0<ε)
    (l : ℕ→ℕ) (t q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T)) (hl : Tendsto l atTop atTop)
    (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ : G[k]→M[k])
    (hLog : ∀ u,ginibreAngularStepEnergy u<ε → ζ u=ginibreHermitianLogNear u.val)
    (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
    (hTr : ∀ n (u : Fin (l n+1)→G[k]),
      let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u))
    (hMem : ∀ n (u : Fin (l n+1)→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (X n u) i‖≤
        A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (u j)‖) i) :
    ∀ e>0,Tendsto (fun n ↦ ginibreSpectralHeatBridge k (t n) (l n)
      {u | e < dist (crossoverCompactBridgeInterpolatedPath (l n)
        (crossoverCompactDecodedChartIncrements (X n u))) (crossoverCompactBridgeInterpolatedPath (l n) u)})
      atTop (𝓝 0) := by
  intro e he
  obtain ⟨R,s,hR,hs,H⟩ := exists_dist_crossoverCompactFractionalGauge_path_le k hk hqMax₀ hqMax₁
  obtain ⟨K,hK,H⟩ := H hm₀ hm hA
  obtain ⟨δ,hδ,_,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let r := min R (δ/(2*D))
  have hr : 0<r := lt_min hR (div_pos hδ (by positivity))
  let c := A/(1-m)
  have hc : 0<c := div_pos hA (sub_pos.mpr hm)
  let v := min s (r/c)
  have hv : 0<v := lt_min hs (div_pos hr hc)
  obtain ⟨a₀,_,ζ₀,ha₀,ha₀ε,_,_,_,hHerm₀,hLog₀,hZero₀,_,hNorm₀⟩ :=
    exists_ginibreClippedUnitaryLog_energy (k:=k) hε hv
  have hCrit : ∀ᶠ n in atTop,0<t n ∧ 1≤l n ∧ T/2≤(l n+1:ℝ)*t n ∧ (l n+1:ℝ)*t n≤T+1 := by
    filter_upwards [hl.eventually_ge_atTop 1,hTime.eventually_const_le (half_lt_self hT),
      hTime.eventually_le_const (show T<T+1 by linarith)] with n hn hlo hhi
    exact ⟨ht n,hn,hlo,hhi⟩
  apply tendsto_crossoverCompactBridge_pathError_zero k (half_pos hT) (show T/2≤T+1 by linarith)
    ha₀ hK l t ht₀ hCrit (fun n u ↦ crossoverCompactDecodedChartIncrements (X n u)) ?_ he
  refine Eventually.of_forall fun n u hu a ha hSize ↦ ?_
  let p := (finRotate (l n+1)).symm
  let b := ginibreAngularIncrementWeight (q n)
  let ξ := ginibreCyclicCoordinateMatrix (X n u)
  have hEq : ζ ∘ u=ζ₀ ∘ u := by
    funext i
    exact (hLog _ ((hu i).trans_le ha₀ε)).trans (hLog₀ _ (hu i)).1.symm
  have hZ₀ (i : Fin (l n+1)) : ‖ζ (u i)‖≤v := by
    change ‖(ζ ∘ u) i‖≤v
    rw [hEq]
    exact hNorm₀ _
  have hMem₀ (i : Fin (l n+1)) :
      ‖ξ i‖≤A*ginibreGeometricMemory p m (fun j ↦ ‖ζ₀ (u j)‖) i := by
    have h := hMem n u i
    change ‖ξ i‖≤A*ginibreGeometricMemory p m (fun j ↦ ‖(ζ ∘ u) j‖) i at h
    rwa [hEq] at h
  have hξ (i : Fin (l n+1)) : (ξ i).IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix (X n u) i
  have hX (i : Fin (l n+1)) : ‖ξ i‖≤r := by
    calc
      _ ≤ A*(v/(1-m)) := (hMem n u i).trans (mul_le_mul_of_nonneg_left
        (ginibreGeometricMemory_le_const p hm₀ hm _ (fun _ ↦ norm_nonneg _) hZ₀ i) hA.le)
      _ = c*v := by dsimp only [c]; ring
      _ ≤ c*(r/c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = r := by field_simp
  have hScaled {b : ℝ} (hb : |b|≤D) (i : Fin (l n+1)) : ‖b • ξ i‖<δ := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ D*(δ/(2*D)) := mul_le_mul hb ((hX i).trans (min_le_right _ _)) (norm_nonneg _) hD₀.le
      _ = δ/2 := by field_simp
      _ < δ := half_lt_self hδ
  obtain ⟨hb,hb'⟩ := hWeights (q n) (hRange n)
  have hH (i : Fin (l n+1)) : (ginibreCyclicIncrementTransfer p b (1-b) ξ i).IsHermitian :=
    hHerm _ _ ((hξ (p i)).smul (IsSelfAdjoint.all b)) ((hξ i).smul (IsSelfAdjoint.all (1-b)))
      (hScaled hb _) (hScaled hb' _)
  have hC := hTr n u
  rw [hEq] at hC
  have hTrans : ginibreCyclicIncrementTransfer p b (1-b) ξ=ζ₀ ∘ u :=
    ginibreCyclicIncrementTransfer_eq_of_coordinate_eq p b (1-b) (X n u) (ζ₀ ∘ u)
      (fun i ↦ hHerm₀ _) hH hC
  exact H (l n) (hRange n) ζ₀ (fun v' ↦ ⟨hHerm₀ v',(hNorm₀ v').trans (min_le_left _ _)⟩)
    (fun v' hv' ↦ (hLog₀ v' hv').2) hZero₀ u ξ hξ
    (fun i ↦ (hX i).trans (min_le_left _ _)) hTrans hMem₀ hu ha hSize

end NHBandPoisson
