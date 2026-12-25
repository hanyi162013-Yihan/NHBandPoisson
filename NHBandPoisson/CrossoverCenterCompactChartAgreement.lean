module

public import NHBandPoisson.GinibreClippedLogNorm
public import NHBandPoisson.GinibreCyclicTransferRegularity
public import NHBandPoisson.GinibreCyclicChartInverseMap
public import NHBandPoisson.GinibreGeometricMemory
public import NHBandPoisson.CrossoverCompactChartDecodedPath

/-! The determinant and compact path limits can use different inverse
charts and still coincide on a smaller fixed step-energy cutoff. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin k×Fin k)→ℝ)

structure CrossoverCenterAngularChart (k : ℕ) (l : ℕ→ℕ) (δ : ℝ)
    (ζ : G[k]→M[k]) (Z : ∀ n,(J[l n]→G[k])→V[k,l n]) : Prop where
  log_near : ∀ u, ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val
  coordinate_transfer : ∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
    let a := ginibreAngularIncrementWeight 0
    ginibreCyclicCoordinateTransfer p a (1-a) (Z n u)=ginibreCyclicCoordinateEncode (ζ ∘ u)
  memory_bound : ∃ m A : ℝ, 0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (u : J[l n]→G[k]) i,
    ‖ginibreCyclicCoordinateMatrix (Z n u) i‖≤
      A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (u j)‖) i

theorem exists_crossoverCenterCompactChart_radius_on_small_steps
    (k : ℕ) (l : ℕ→ℕ) (ζ : G[k]→M[k]) (Z : ∀ n,(J[l n]→G[k])→V[k,l n])
    {δ R m A : ℝ} (hδ : 0<δ) (hR : 0<R) (hm₀ : 0≤m) (hm : m<1) (hA : 0<A)
    (hLog : ∀ u,ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val)
    (hMem : ∀ n (ω : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z n ω) i‖≤
        A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (ω j)‖) i) :
    ∃ ε>0, ε≤δ ∧ ∀ n (ω : J[l n]→G[k]), (∀ i,ginibreAngularStepEnergy (ω i)<ε) →
      ∀ i,‖ginibreCyclicCoordinateMatrix (Z n ω) i‖≤R := by
  let s := R*(1-m)/A
  have hs : 0<s := div_pos (mul_pos hR (sub_pos.mpr hm)) hA
  obtain ⟨ε,_,η,hε,hεδ,_,_,_,_,hLogη,_,_,hη⟩ := exists_ginibreClippedUnitaryLog_energy (k:=k) hδ hs
  refine ⟨ε,hε,hεδ,?_⟩
  intro n ω hCut i
  have hNorm (j : J[l n]) : ‖ζ (ω j)‖≤s := by
    have hEq : ζ (ω j)=η (ω j) :=
      (hLog _ ((hCut j).trans_le hεδ)).trans (hLogη _ (hCut j)).1.symm
    rw [hEq]
    exact hη _
  refine (hMem n ω i).trans ((mul_le_mul_of_nonneg_left
    (ginibreGeometricMemory_le_const (finRotate (l n+1)).symm hm₀ hm _ (fun _ ↦ norm_nonneg _) hNorm i)
    hA.le).trans_eq ?_)
  dsimp only [s]
  field_simp [hA.ne', (sub_pos.mpr hm).ne']

set_option maxHeartbeats 6500000 in
theorem CrossoverCenterAngularChart.exists_small_extension
    {k : ℕ} {l : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,(J[l n]→G[k])→V[k,l n]}
    (h : CrossoverCenterAngularChart k l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n, Measurable (Z n)) {R S : ℝ} (hR : 0<R) (hS : 0<S) :
    ∃ (e : ℝ) (ζ₀ : G[k]→M[k]) (Z₀ : ∀ n,(J[l n]→G[k])→V[k,l n]),
      0<e ∧ e≤δ ∧ Measurable ζ₀ ∧ (∀ n, Measurable (Z₀ n)) ∧
      (∀ u, (ζ₀ u).IsHermitian ∧ ‖ζ₀ u‖≤S) ∧
      (∀ u, ginibreAngularStepEnergy u<e →
        ζ₀ u=ζ u ∧ ginibreMatrixExponential (Complex.I • ζ₀ u)=u.val) ∧
      (∀ n u, (∀ i, ginibreAngularStepEnergy (u i)<e) → Z₀ n u=Z n u) ∧
      (∀ n u i, ‖ginibreCyclicCoordinateMatrix (Z₀ n u) i‖≤R) ∧
      (∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight 0
        ginibreCyclicCoordinateTransfer p a (1-a) (Z₀ n u)=ginibreCyclicCoordinateEncode (ζ₀ ∘ u)) ∧
      (∀ n (u : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight 0
        ginibreCyclicIncrementTransfer p a (1-a) (ginibreCyclicCoordinateMatrix (Z₀ n u))=ζ₀ ∘ u) := by
  obtain ⟨m,A,hm₀,hm,hA,hMem⟩ := h.memory_bound
  obtain ⟨d,hd,_,hHermProd,_⟩ := exists_ginibreHermitianLogProduct_chart (k:=k)
  obtain ⟨D,hD,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound (qMax:=0) le_rfl zero_lt_one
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
    hH,?_,?_,fun n u i ↦ (hBound n u i).trans (min_le_left _ _),hTr,?_⟩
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
    obtain ⟨hβ,hβ'⟩ := hWeights 0 ⟨le_rfl,le_rfl⟩
    have hξ (i : J[l n]) : (ξ i).IsHermitian := isHermitian_ginibreCyclicCoordinateMatrix _ _
    have hProd (i : J[l n]) : (ginibreCyclicIncrementTransfer pred β (1-β) ξ i).IsHermitian :=
      hHermProd _ _ ((hξ (pred i)).smul (IsSelfAdjoint.all β)) ((hξ i).smul (IsSelfAdjoint.all (1-β)))
        (hScaled hβ _) (hScaled hβ' _)
    exact ginibreCyclicIncrementTransfer_eq_of_coordinate_eq pred β (1-β) (Z₀ n u) (ζ₀ ∘ u)
      (fun i ↦ (hH (u i)).1) hProd (hTr n u)

set_option maxHeartbeats 6200000 in
theorem exists_crossoverCompactCharts_eq_on_small_steps
    (k : ℕ) (hk : 0<k) {qMax : ℝ} (hqMax₀ : 0≤qMax) (hqMax₁ : qMax<1)
    (l : ℕ→ℕ) (q : ℕ→ℝ) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (ζ₁ ζ₂ : G[k]→M[k]) (Z₁ Z₂ : ∀ n,(J[l n]→G[k])→V[k,l n])
    {δ₁ δ₂ m₁ m₂ A₁ A₂ : ℝ}
    (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂)
    (hm₁₀ : 0≤m₁) (hm₁ : m₁<1) (hA₁ : 0<A₁) (hm₂₀ : 0≤m₂) (hm₂ : m₂<1) (hA₂ : 0<A₂)
    (hLog₁ : ∀ u,ginibreAngularStepEnergy u<δ₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hLog₂ : ∀ u,ginibreAngularStepEnergy u<δ₂ → ζ₂ u=ginibreHermitianLogNear u.val)
    (hTr₁ : ∀ n (ω : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₁ n ω)=ginibreCyclicCoordinateEncode (ζ₁ ∘ ω))
    (hTr₂ : ∀ n (ω : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight (q n)
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₂ n ω)=ginibreCyclicCoordinateEncode (ζ₂ ∘ ω))
    (hMem₁ : ∀ n (ω : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₁ n ω) i‖≤
        A₁*ginibreGeometricMemory (finRotate (l n+1)).symm m₁ (fun j ↦ ‖ζ₁ (ω j)‖) i)
    (hMem₂ : ∀ n (ω : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₂ n ω) i‖≤
        A₂*ginibreGeometricMemory (finRotate (l n+1)).symm m₂ (fun j ↦ ‖ζ₂ (ω j)‖) i) :
    ∃ ε>0, ε≤δ₁ ∧ ε≤δ₂ ∧ ∀ n (ω : J[l n]→G[k]),
      (∀ i,ginibreAngularStepEnergy (ω i)<ε) → ζ₁ ∘ ω=ζ₂ ∘ ω ∧ Z₁ n ω=Z₂ n ω := by
  obtain ⟨R,hR,H⟩ := exists_ginibreCyclicCoordinateTransfer_regular (k:=k) hk hqMax₀ hqMax₁ (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨ε₁,hε₁,hδ₁',hR₁⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    k l ζ₁ Z₁ hδ₁ hR hm₁₀ hm₁ hA₁ hLog₁ hMem₁
  obtain ⟨ε₂,hε₂,hδ₂',hR₂⟩ := exists_crossoverCenterCompactChart_radius_on_small_steps
    k l ζ₂ Z₂ hδ₂ hR hm₂₀ hm₂ hA₂ hLog₂ hMem₂
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,(min_le_left _ _).trans hδ₁',(min_le_right _ _).trans hδ₂',?_⟩
  intro n ω hCut
  have hCut₁ (i : J[l n]) : ginibreAngularStepEnergy (ω i)<ε₁ := (hCut i).trans_le (min_le_left _ _)
  have hCut₂ (i : J[l n]) : ginibreAngularStepEnergy (ω i)<ε₂ := (hCut i).trans_le (min_le_right _ _)
  have hLog : ζ₁ ∘ ω=ζ₂ ∘ ω := funext fun i ↦
    (hLog₁ _ ((hCut₁ i).trans_le hδ₁')).trans (hLog₂ _ ((hCut₂ i).trans_le hδ₂')).symm
  exact ⟨hLog,(H (l n) (q n) (hq n)).1 (hR₁ n ω hCut₁) (hR₂ n ω hCut₂)
    ((hTr₁ n ω).trans ((congrArg ginibreCyclicCoordinateEncode hLog).trans (hTr₂ n ω).symm))⟩

set_option maxHeartbeats 6200000 in
theorem exists_crossoverCenterCompactCharts_eq_on_small_steps
    (k : ℕ) (hk : 0<k) (l : ℕ→ℕ)
    (ζ₁ ζ₂ : G[k]→M[k]) (Z₁ Z₂ : ∀ n,(J[l n]→G[k])→V[k,l n])
    {δ₁ δ₂ m₁ m₂ A₁ A₂ : ℝ}
    (hδ₁ : 0<δ₁) (hδ₂ : 0<δ₂)
    (hm₁₀ : 0≤m₁) (hm₁ : m₁<1) (hA₁ : 0<A₁) (hm₂₀ : 0≤m₂) (hm₂ : m₂<1) (hA₂ : 0<A₂)
    (hLog₁ : ∀ u,ginibreAngularStepEnergy u<δ₁ → ζ₁ u=ginibreHermitianLogNear u.val)
    (hLog₂ : ∀ u,ginibreAngularStepEnergy u<δ₂ → ζ₂ u=ginibreHermitianLogNear u.val)
    (hTr₁ : ∀ n (ω : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight 0
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₁ n ω)=ginibreCyclicCoordinateEncode (ζ₁ ∘ ω))
    (hTr₂ : ∀ n (ω : J[l n]→G[k]), let p := (finRotate (l n+1)).symm
      let a := ginibreAngularIncrementWeight 0
      ginibreCyclicCoordinateTransfer p a (1-a) (Z₂ n ω)=ginibreCyclicCoordinateEncode (ζ₂ ∘ ω))
    (hMem₁ : ∀ n (ω : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₁ n ω) i‖≤
        A₁*ginibreGeometricMemory (finRotate (l n+1)).symm m₁ (fun j ↦ ‖ζ₁ (ω j)‖) i)
    (hMem₂ : ∀ n (ω : J[l n]→G[k]) i,
      ‖ginibreCyclicCoordinateMatrix (Z₂ n ω) i‖≤
        A₂*ginibreGeometricMemory (finRotate (l n+1)).symm m₂ (fun j ↦ ‖ζ₂ (ω j)‖) i) :
    ∃ ε>0, ε≤δ₁ ∧ ε≤δ₂ ∧ ∀ n (ω : J[l n]→G[k]),
      (∀ i,ginibreAngularStepEnergy (ω i)<ε) → ζ₁ ∘ ω=ζ₂ ∘ ω ∧ Z₁ n ω=Z₂ n ω := by
  exact exists_crossoverCompactCharts_eq_on_small_steps k hk le_rfl zero_lt_one l (fun _ ↦ 0)
    (fun _ ↦ ⟨le_rfl,le_rfl⟩) ζ₁ ζ₂ Z₁ Z₂ hδ₁ hδ₂ hm₁₀ hm₁ hA₁ hm₂₀ hm₂ hA₂
    hLog₁ hLog₂ hTr₁ hTr₂ hMem₁ hMem₂

end NHBandPoisson
