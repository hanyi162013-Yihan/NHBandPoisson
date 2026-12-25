module

public import NHBandPoisson.CrossoverCenterPhysicalMixedBridgeLimit
public import NHBandPoisson.CrossoverCenterPhysicalPositiveBridgeLimit

/-! The two pure quadratic limits and the vanishing mixed coefficient
combine on the same product of compact and positive references. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

theorem crossoverCenterPhysicalTraceLogQuadratic_eq_coefficients {l k : ℕ}
    (x : J[l]→X[k]) (Y : J[l]→M[k]) :
    crossoverCenterPhysicalTraceLogQuadratic x Y =
      crossoverCenterPhysicalPositiveCoefficient x+crossoverCenterAngularQuadraticCoefficient Y+
        crossoverCenterPhysicalMixedTraceLog x Y := by
  exact crossoverCenterPhysicalTraceLogQuadratic_split x Y

set_option maxHeartbeats 8300000 in
theorem tendsto_measureReal_crossoverCenterPhysicalJointQuadratic_norm_gt
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Y : ∀ n,Ω n→J[l n]→M[k]) (hY : ∀ n,Measurable (Y n))
    (hHerm : ∀ n ω i,(Y n ω i).IsHermitian) {B : ℝ} (hB : 0≤B)
    (hEnergy : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∑ i,((Y n ω i).trace.re)^2) (ν n) ∧
      (∫ ω,∑ i,((Y n ω i).trace.re)^2 ∂ν n)≤B)
    (a : ℂ) (hAng : ∀ e>0, Tendsto (fun n ↦ (ν n).real
      {ω | e<‖crossoverCenterAngularQuadraticCoefficient (Y n ω)-a‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0<ε) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let p : ℂ := ((-3*τ*(k+1:ℝ)^3/16:ℝ):ℂ)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real
      {z : Ω n×Pair[l n,k] | ε<‖crossoverCenterPhysicalTraceLogQuadratic
        (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-(p+a)‖}) atTop (𝓝 0) := by
  intro ρ p
  let e := ε/3
  have he : 0<e := div_pos hε (by norm_num)
  let μ n := (ν n).prod (ρ n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ isProbabilityMeasure_crossoverHierarchicalFrameCoupling
    (l n) 0 (W n)
    (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
    (k+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  let P n (z : Pair[l n,k]) := crossoverCenterPhysicalPositiveCoefficient (ginibreFrameCloseCoordinates z.1)
  let A n (ω : Ω n) := crossoverCenterAngularQuadraticCoefficient (Y n ω)
  let Q n (z : Ω n×Pair[l n,k]) := crossoverCenterPhysicalMixedTraceLog (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)
  let E n : Set (Ω n) := {ω | e<‖A n ω-a‖}
  let F n : Set (Pair[l n,k]) := {z | e<‖P n z-p‖}
  let G n : Set (Ω n×Pair[l n,k]) := {z | e<‖Q n z‖}
  have hE : Tendsto (fun n ↦ (ν n).real (E n)) atTop (𝓝 0) := hAng e he
  have hRatio' : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  have hF : Tendsto (fun n ↦ (ρ n).real (F n)) atTop (𝓝 0) := by
    simpa only [ρ,F,P,p,Nat.cast_add,Nat.cast_one] using
      tendsto_measureReal_crossoverCenterPhysicalPositiveFrameBridge_norm_gt k l hl W hWidth hRatio' he
  have hG : Tendsto (fun n ↦ (μ n).real (G n)) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverCenterPhysicalMixedFrameBridge_norm_gt ν k l hl W hWidth Y hY hHerm hB hEnergy he
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by simpa only [add_zero] using (hE.add hF).add hG)
  have hSub : {z : Ω n×Pair[l n,k] | ε<‖crossoverCenterPhysicalTraceLogQuadratic
      (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-(p+a)‖}⊆
      (((E n)×ˢuniv)∪(univ×ˢ(F n)))∪G n := by
    intro z hz
    by_contra hOut
    have hA₀ : ‖A n z.1-a‖≤e := le_of_not_gt fun h ↦ hOut (Or.inl (Or.inl ⟨h,mem_univ _⟩))
    have hP₀ : ‖P n z.2-p‖≤e := le_of_not_gt fun h ↦ hOut (Or.inl (Or.inr ⟨mem_univ _,h⟩))
    have hQ₀ : ‖Q n z‖≤e := le_of_not_gt fun h ↦ hOut (Or.inr h)
    have hEq : crossoverCenterPhysicalTraceLogQuadratic (ginibreFrameCloseCoordinates z.2.1) (Y n z.1)-
        (p+a)=(P n z.2-p)+(A n z.1-a)+Q n z := by
      rw [crossoverCenterPhysicalTraceLogQuadratic_eq_coefficients]
      change P n z.2+A n z.1+Q n z-(p+a)=_
      abel
    have hNorm := (norm_add_le ((P n z.2-p)+(A n z.1-a)) (Q n z)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hP₀ hA₀)) hQ₀)
    exact (show ε<‖crossoverCenterPhysicalTraceLogQuadratic (ginibreFrameCloseCoordinates z.2.1)
      (Y n z.1)-(p+a)‖ from hz).not_ge
        (hEq ▸ hNorm.trans_eq (by unfold e; ring))
  refine (measureReal_mono (μ:=μ n) hSub).trans ((measureReal_union_le _ _).trans ?_)
  have hUnion : (μ n).real (((E n)×ˢuniv)∪(univ×ˢ(F n)))≤
      (μ n).real ((E n)×ˢuniv)+(μ n).real (univ×ˢ(F n)) := measureReal_union_le _ _
  refine (add_le_add hUnion (le_refl ((μ n).real (G n)))).trans_eq ?_
  change (((ν n).prod (ρ n)).real ((E n)×ˢuniv))+(((ν n).prod (ρ n)).real (univ×ˢ(F n)))+
    (μ n).real (G n)=_
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,mul_one,one_mul]

end NHBandPoisson
