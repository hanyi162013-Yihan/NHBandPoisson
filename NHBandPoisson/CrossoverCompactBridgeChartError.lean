module

public import NHBandPoisson.CrossoverCompactChartActionApproximation
public import NHBandPoisson.CrossoverCompactBridgeMaxLog
public import NHBandPoisson.GinibreCyclicChartInverseMap

/-! A moving cutoff makes the chart action expansion uniform on a
set whose complement has vanishing compact bridge probability. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Matrix
open scoped BigOperators ENNReal Matrix.Norms.Operator Topology

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (Fin (l+1)×(Fin k×Fin k)→ℝ)

theorem ginibreCyclicIncrementTransfer_eq_of_coordinate_eq {k l : ℕ}
    (p : Fin (l+1)≃Fin (l+1)) (a b : ℝ) (X : V[k,l]) (z : Fin (l+1)→M[k])
    (hZ : ∀ i,(z i).IsHermitian)
    (hH : ∀ i,(ginibreCyclicIncrementTransfer p a b (ginibreCyclicCoordinateMatrix X) i).IsHermitian)
    (h : ginibreCyclicCoordinateTransfer p a b X=ginibreCyclicCoordinateEncode z) :
    ginibreCyclicIncrementTransfer p a b (ginibreCyclicCoordinateMatrix X)=z := by
  let w := ginibreCyclicIncrementTransfer p a b (ginibreCyclicCoordinateMatrix X)
  funext i
  have he : ginibreHermitianCoordinateReadout k (w i)=ginibreHermitianCoordinateReadout k (z i) :=
    funext fun j ↦ congrFun h (i,j)
  have hm := congrArg (ginibreHermitianCoordinateMap k) he
  rwa [ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hH i),
    ginibreHermitianCoordinateMap_readout_of_isHermitian _ (hZ i)] at hm

def crossoverCompactChartActionRemainder {k l : ℕ} (W q : ℝ)
    (ξ z : Fin (l+1)→M[k]) : ℂ :=
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  let Ψ := ginibreCyclicLinearFilterInverse p a (1-a) (l+1)
  let Y := Ψ z
  let Q := Ψ (crossoverCompactFilteredCommutator p a (1-a) Y)
  let H := -(W*(1-q)/3)*(∑ i,ginibreHilbertSchmidtSq (z i))
  let R := crossoverCompactLinearActionRealCorrection p W q Y
  let θ := crossoverCompactLinearActionPhase p W Y
  let V := crossoverCompactInverseVariationAction p W Y Q
  ginibreCyclicOrdinaryAngularAction p W q ξ-((H:ℂ)+(R:ℂ)+Complex.I*(θ:ℂ)+V)

set_option maxHeartbeats 8800000 in
theorem tendsto_measureReal_crossoverCompactBridge_chartActionRemainder
    (k : ℕ) (hk : 0<k) {T S qMax : ℝ} (hT : 0<T) (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (t W q : ℕ→ℝ) (ht : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0)) (hW : ∀ n,0≤W n)
    (hTime : Tendsto (fun n ↦ (l n+1:ℝ)*t n) atTop (𝓝 T))
    (hWidth : Tendsto (fun n ↦ W n*t n) atTop (𝓝 S)) (hRange : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ : G[k]→M[k]) (hζ : ∀ u,(ζ u).IsHermitian)
    (X : ∀ n,(Fin (l n+1)→G[k])→V[k,l n])
    (hEq : ∀ n (u : Fin (l n+1)→G[k]),
      let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (X n u)=ginibreCyclicCoordinateEncode (ζ ∘ u))
    {m A : ℝ} (hm₀ : 0≤m) (hm : m<1) (hA : 0<A)
    (hMem : ∀ n (u : Fin (l n+1)→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (X n u) i‖≤
        A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (u j)‖) i)
    (hMax : Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
      {u | ∃ i,crossoverCompactMovingLogRadius (t n)<‖ζ (u i)‖}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ (ginibreSpectralHeatBridge k (t n) (l n)).real
      {u | e < ‖crossoverCompactChartActionRemainder (W n) (q n)
          (ginibreCyclicCoordinateMatrix (X n u)) (ζ ∘ u)‖}) atTop (𝓝 0) := by
  intro e he
  obtain ⟨C,δ,hC,hδ,hApprox⟩ := exists_norm_crossoverCompactChartAction_sub_linearCorrections_le
    (k:=k) hk hqMax₀ hqMax₁
  obtain ⟨s,hs,_,hHerm,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hqMax₀ hqMax₁
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let ρ n := crossoverCompactMovingLogRadius (t n)
  let B := A/(1-m)
  have hB : 0<B := div_pos hA (sub_pos.mpr hm)
  let R n := B*ρ n
  let d n := C*(l n+1:ℝ)*(W n*(R n)^5+(R n)^3)
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R,ρ,mul_zero] using (tendsto_crossoverCompactMovingLogRadius_zero t ht₀).const_mul B
  have hδ' : ∀ᶠ n in atTop,R n≤δ := hR.eventually_le_const hδ
  have hs' : ∀ᶠ n in atTop,R n<s/D := hR.eventually_lt_const (div_pos hs hD₀)
  have hTime' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)*t n) atTop (𝓝 T) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hTime
  have hTot : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)*t n≤T+1 := hTime'.eventually_le_const (by linarith)
  have hWt : ∀ᶠ n in atTop,W n*t n≤S+1 := hWidth.eventually_le_const (by linarith)
  have hFifth := tendsto_crossoverCompactMovingLogRadius_fifth_zero (fun n ↦ l n+1) t W ht hW ht₀
    (show 0≤T+1 by positivity) hTot hWt
  have hCube := tendsto_crossoverCompactMovingLogRadius_cube_zero (fun n ↦ l n+1) t ht ht₀ hTime'
  have hLim : Tendsto d atTop (𝓝 0) := by
    have h := (hFifth.const_mul (C*B^5)).add (hCube.const_mul (C*B^3))
    rw [mul_zero,mul_zero,add_zero] at h
    refine h.congr fun n ↦ ?_
    dsimp only [d,R,ρ]
    push_cast
    ring
  let ν n := ginibreSpectralHeatBridge k (t n) (l n)
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge k (ht n) _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hMax
  filter_upwards [hδ',hs',hLim.eventually_le_const he] with n hnδ hns hne
  refine measureReal_mono (μ:=ν n) ?_ (measure_ne_top _ _)
  intro u hu
  by_contra hExit
  have hSmall (i : Fin (l n+1)) : ‖ζ (u i)‖≤ρ n := le_of_not_gt fun hi ↦ hExit ⟨i,hi⟩
  let p := (finRotate (l n+1)).symm
  let a := ginibreAngularIncrementWeight (q n)
  let ξ := ginibreCyclicCoordinateMatrix (X n u)
  have hNorm (i : Fin (l n+1)) : ‖ξ i‖≤R n :=
    (hMem n u i).trans ((mul_le_mul_of_nonneg_left
      (ginibreGeometricMemory_le_const p hm₀ hm _ (fun _ ↦ norm_nonneg _) hSmall i) hA.le).trans_eq
      (by dsimp only [R,B]; ring))
  have hξ (i : Fin (l n+1)) : (ξ i).IsHermitian := by
    dsimp only [ξ,ginibreCyclicCoordinateMatrix]
    rw [ginibreHermitianCoordinateMap_apply]
    exact isHermitian_ginibreHermitianRealCoordinates _
  have hScaled {b : ℝ} (hb : |b|≤D) (i : Fin (l n+1)) : ‖b • ξ i‖<s := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hb (hNorm i) (norm_nonneg _) hD₀.le).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hD₀).mp hns)
  obtain ⟨ha,hb⟩ := hWeights (q n) (hRange n)
  have hH (i : Fin (l n+1)) : (ginibreCyclicIncrementTransfer p a (1-a) ξ i).IsHermitian :=
    hHerm _ _ ((hξ (p i)).smul (IsSelfAdjoint.all a)) ((hξ i).smul (IsSelfAdjoint.all (1-a)))
      (hScaled ha _) (hScaled hb _)
  have hTrans : ginibreCyclicIncrementTransfer p a (1-a) ξ=ζ ∘ u :=
    ginibreCyclicIncrementTransfer_eq_of_coordinate_eq p a (1-a) (X n u) (ζ ∘ u)
      (fun i ↦ hζ (u i)) hH (hEq n u)
  have hE : ‖crossoverCompactChartActionRemainder (W n) (q n) ξ (ζ ∘ u)‖≤d n :=
    hApprox (l n) (hRange n) (hW n) ξ (ζ ∘ u) (fun i ↦ ⟨hξ i,hNorm i⟩)
      hnδ (fun i ↦ hζ (u i)) hTrans
  exact (not_lt_of_ge (hE.trans hne)) hu

end NHBandPoisson
