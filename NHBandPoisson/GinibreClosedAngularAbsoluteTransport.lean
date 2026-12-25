module

public import NHBandPoisson.GinibreClosedAngularChartMeasure
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import NHBandPoisson.GinibreCyclicHaarJacobianContinuity
public import NHBandPoisson.GinibreOrdinaryAngularWeight

/-! The absolute angular likelihood with its chart cutoff transports
on the exact closed fiber as a positive measure. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 6500000 in
theorem exists_ginibreClosedAngularAbsoluteTransport (k : ℕ) (hk : 0<k)
    {qMax RMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hRMax : 0<RMax) :
    ∃ R : ℝ,0<R ∧ R≤RMax ∧ ∀ l : ℕ,∀ q∈Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β := ginibreAngularIncrementWeight q
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β (1-β)
      let J := ginibreCyclicHaarJacobian (k:=k) p β (1-β)
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let Ω := Fin (l+1)→G[k]
      let μ := (Measure.pi (fun _ : Fin l ↦ complexUnitaryHaar (Fin k))).map ginibreClosedIncrements
      ∀ ε : ℝ,∀ ζ : G[k]→M[k],(∀ v,(ζ v).IsHermitian) →
      (∀ v,ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      ∀ ξ : Ω→(Fin (l+1)→M[k]),Measurable ξ →
      (∀ u i,(ξ u i).IsHermitian ∧ ‖ξ u i‖≤R/2) →
      (∀ u,ginibreCyclicIncrementTransfer p β (1-β) (ξ u)=ζ ∘ u) →
      let X (u : Ω) := ginibreCyclicCoordinateEncode (ξ u)
      ∀ W : ℝ,∀ cut : Ω→ℝ,Continuous cut → (∀ y,0≤cut y) →
      (∀ u,(∃ i,ε≤ginibreAngularStepEnergy (u i)) → cut u=0) →
      ∃ f : Ω→ℝ,Continuous f ∧ f.support⊆E '' S ∧
        (∀ x∈S,f (E x)=cut (E (T x))*
          Real.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x)).re) ∧
        let g (u : Ω) := cut u*Real.exp (ginibreCyclicOrdinaryAngularAction p W q (ξ u)).re/J (X u)
        Continuous g ∧
        (μ.withDensity (fun u ↦ ENNReal.ofReal (g u))).map (E ∘ X)=
          μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
  obtain ⟨rC,hrC,hMeasure⟩ := exists_ginibreClosedAngularChartMeasureTransport k hk hq₀ hq₁
  obtain ⟨rG,hrG,hCover⟩ := exists_ginibreCyclicHeatChartCover k hk hq₀ hq₁
  obtain ⟨rS,hrS,hCont⟩ := exists_continuousOn_ginibreCyclicHaarJacobian k hk hq₀ hq₁
  obtain ⟨C,rJ,_,hrJ,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k) hk hq₀ hq₁
  obtain ⟨rA,hrA,hAction⟩ := exists_continuousAt_ginibreCyclicOrdinaryAngularAction k
  let r₀ := min rC (min rG (min rS (min rJ rA)))
  let R := min RMax r₀
  have hR : 0<R := lt_min hRMax (lt_min hrC (lt_min hrG (lt_min hrS (lt_min hrJ hrA))))
  have hR₀ : R≤r₀ := min_le_right _ _
  refine ⟨R,hR,min_le_left _ _,?_⟩
  intro l q hq p β T J E S Ω μ ε ζ hHerm hExp ξ hξ hSize hTransfer X W cut hcut hcut₀ hZero
  have hSub {r : ℝ} (hr : R≤r) : S⊆ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r :=
    fun _ hx i ↦ (hx i).trans hr
  have hRC := hR₀.trans (min_le_left rC _)
  have hRG := hR₀.trans ((min_le_right rC _).trans (min_le_left rG _))
  have hRS := hR₀.trans ((min_le_right rC _).trans ((min_le_right rG _).trans (min_le_left rS _)))
  have hRJ := hR₀.trans ((min_le_right rC _).trans ((min_le_right rG _).trans
    ((min_le_right rS _).trans (min_le_left rJ _))))
  have hRA := hR₀.trans ((min_le_right rC _).trans ((min_le_right rG _).trans
    ((min_le_right rS _).trans (min_le_right rJ _))))
  have hd := ginibreCyclicAngularLinearJacobian_pos k l hq.1 (hq.2.trans_lt hq₁)
  have hJ₀ (x : V[k,l]) (hx : x∈S) : 0<J x := by
    obtain ⟨e,_,he⟩ := hJac l q hq x (fun i ↦ (hx i).trans hRJ)
    change J x=_ at he
    rw [he]
    exact mul_pos hd (Real.exp_pos _)
  obtain ⟨hCompact,hInj,hInjT,hGeom⟩ := hCover l q hq R hR hRG
  obtain ⟨hXS,hRound,hBI,hBack⟩ := hGeom ε ζ hHerm hExp ξ hSize hTransfer
  have hT := (hCont l q hq).1.mono (hSub hRS)
  have hJ := (hCont l q hq).2.mono (hSub hRS)
  have hE : Continuous E := continuous_ginibreProductExponential
  have hMat : Continuous (ginibreCyclicCoordinateMatrix (k:=k) (J:=Fin (l+1))) :=
    continuous_pi fun i ↦
      (ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous
  have hAct (x : V[k,l]) (hx : x∈S) :
      ContinuousAt (fun y : V[k,l] ↦ ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix y)) x :=
    (hAction p W q (ginibreCyclicCoordinateMatrix x) (hSub hRA hx)).comp hMat.continuousAt
  let v (x : V[k,l]) := cut (E (T x))*
    Real.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x)).re
  have hv : ContinuousOn v S :=
    ((hcut.comp hE).comp_continuousOn hT).mul
      ((Real.continuous_exp.comp Complex.continuous_re).comp_continuousOn
        (fun x hx ↦ (hAct x hx).continuousWithinAt))
  have hInside (x : V[k,l]) (hx : x∈S) (hv₀ : v x≠0) :
      ∀ i,ginibreAngularStepEnergy (E (T x) i)<ε := by
    intro i
    by_contra hi
    exact hv₀ (by unfold v; rw [hZero _ ⟨i,le_of_not_gt hi⟩,zero_mul])
  have hX : Measurable X := by
    apply measurable_pi_iff.mpr
    intro i
    simp only [X,ginibreCyclicCoordinateEncode,ginibreHermitianCoordinateReadout_apply]
    apply Complex.measurable_re.comp
    have hEntry (a b : Fin k) : Measurable (fun u : Ω ↦ ξ u i.1 a b) :=
      ((measurable_pi_apply i.1).comp hξ).eval_matrix
    unfold ginibreComplexHermitianReadout
    split_ifs
    · exact hEntry _ _
    · exact ((hEntry _ _).add (hEntry _ _)).div_const _
    · exact ((hEntry _ _).sub (hEntry _ _)).div_const _
  have hρ : Measurable (E ∘ X) := hE.measurable.comp hX
  obtain ⟨f,g,hf,hg,hfS,hgS,hOn,hM⟩ := hMeasure l q hq S hCompact (hSub hRC)
    hT hJ hJ₀ hInj hInjT v hv (fun x _ ↦ mul_nonneg (hcut₀ _) (Real.exp_nonneg _))
    (fun x hx hn ↦ ⟨(hBack x hx (hInside x hx hn)).2,hBI (hInside x hx hn)⟩)
    (E ∘ X) hρ (fun x hx hn ↦ congrArg E (hBack x hx (hInside x hx hn)).1.symm)
  refine ⟨f,hf,hfS,fun x hx ↦ (hOn x hx).1,?_⟩
  intro g'
  have hEq : g=g' := by
    funext u
    by_cases hu : ∀ i,ginibreAngularStepEnergy (u i)<ε
    · have hMatX : ginibreCyclicCoordinateMatrix (X u)=ξ u :=
        funext (ginibreCyclicCoordinateMatrix_encode _ (fun j ↦ (hSize u j).1))
      have hRound' : E (T (X u))=u := hRound u hu
      calc
        _ = g (E (T (X u))) := congrArg g hRound'.symm
        _ = v (X u)/J (X u) := (hOn (X u) (hXS u)).2
        _ = _ := by unfold v g'; rw [hRound',hMatX]
    · obtain ⟨i,hi⟩ := not_forall.mp hu
      have h0 := hZero u ⟨i,le_of_not_gt hi⟩
      change g u=cut u*_/_
      rw [h0,zero_mul,zero_div]
      by_cases hy : u∈E '' (T '' S)
      · obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hy
        rw [(hOn x hx).2]
        unfold v
        rw [h0,zero_mul,zero_div]
      · exact Function.support_subset_iff'.mp hgS u hy
  exact ⟨hEq ▸ hg,hEq ▸ hM⟩

end NHBandPoisson
