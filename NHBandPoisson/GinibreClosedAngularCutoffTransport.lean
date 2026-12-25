module

public import NHBandPoisson.GinibreClosedAngularChartTests
public import NHBandPoisson.GinibreCyclicHeatChartCover
public import NHBandPoisson.GinibreCyclicHaarJacobianContinuity
public import NHBandPoisson.GinibreOrdinaryAngularWeight

/-! The actual angular weight with a continuous cutoff transports to the
closed heat-increment chart, with the exact Haar Jacobian. -/

@[expose] public noncomputable section

open MeasureTheory Set Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 5200000 in
theorem exists_ginibreClosedAngularTestTransport (k : ℕ) (hk : 0<k)
    {qMax RMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hRMax : 0<RMax) :
    ∃ R C : ℝ, 0<R ∧ R≤RMax ∧ 0<C ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      0<d ∧ ContinuousOn J S ∧
      (∀ x∈S, ∃ e : ℝ, |e|≤C*∑ i, ginibreHilbertSchmidtSq (ginibreCyclicCoordinateMatrix x i) ∧
        J x=d*Real.exp e) ∧
      ∀ ε : ℝ, ∀ ζ : G[k] → M[k], (∀ v, (ζ v).IsHermitian) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      ∀ ξ : (Fin (l+1) → G[k]) → (Fin (l+1) → M[k]),
      (∀ u i, (ξ u i).IsHermitian ∧ ‖ξ u i‖≤R/2) →
      (∀ u, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ u)=ζ ∘ u) →
      let X (u : Fin (l+1) → G[k]) := ginibreCyclicCoordinateEncode (ξ u)
      (∀ u, X u∈S) ∧ ∀ W : ℝ,
      ∀ cut : (Fin (l+1) → G[k]) → ℝ, Continuous cut →
      (∀ u, (∃ i, ε≤ginibreAngularStepEnergy (u i)) → cut u=0) →
      ∀ mark : (Fin (l+1) → G[k]) → ℂ, ContinuousOn mark (E '' S) →
      ∃ F G : (Fin (l+1) → G[k]) → ℂ, Continuous F ∧ Continuous G ∧
        F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(cut (E (T x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)) ∧
        (∀ u, G u=(cut u:ℂ)*
          (Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ξ u))/(J (X u):ℂ))*mark (E (X u))) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
          ∫ x : Fin l → G[k], G (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]) := by
  obtain ⟨rC,hrC,hTests⟩ := exists_ginibreClosedAngularChartTests k hk hq₀ hq₁
  obtain ⟨rG,hrG,hCover⟩ := exists_ginibreCyclicHeatChartCover k hk hq₀ hq₁
  obtain ⟨rS,hrS,hCont⟩ := exists_continuousOn_ginibreCyclicHaarJacobian k hk hq₀ hq₁
  obtain ⟨C,rJ,hC,hrJ,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k) hk hq₀ hq₁
  obtain ⟨rA,hrA,hAction⟩ := exists_continuousAt_ginibreCyclicOrdinaryAngularAction k
  let r₀ := min rC (min rG (min rS (min rJ rA)))
  let R := min RMax r₀
  have hR : 0<R := lt_min hRMax (lt_min hrC (lt_min hrG (lt_min hrS (lt_min hrJ hrA))))
  have hR₀ : R≤r₀ := min_le_right _ _
  have hRC : R≤rC := hR₀.trans (min_le_left _ _)
  have hRG : R≤rG := hR₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRS : R≤rS := hR₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hRJ : R≤rJ := hR₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hRA : R≤rA := hR₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨R,C,hR,min_le_left _ _,hC,?_⟩
  intro l q hq p β₀ β₁ T J E S d
  have hd : 0<d := ginibreCyclicAngularLinearJacobian_pos k l hq.1 (hq.2.trans_lt hq₁)
  have hForm (x : V[k,l]) (hx : x∈S) :
      ∃ e : ℝ, |e|≤C*∑ i, ginibreHilbertSchmidtSq (ginibreCyclicCoordinateMatrix x i) ∧
        J x=d*Real.exp e :=
    hJac l q hq x (fun i ↦ (hx i).trans hRJ)
  have hJ (x : V[k,l]) (hx : x∈S) : 0<J x := by
    obtain ⟨e,_,he⟩ := hForm x hx
    rw [he]
    exact mul_pos hd (Real.exp_pos _)
  have hSub {r : ℝ} (hr : R≤r) : S⊆ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) r :=
    fun _ hx i ↦ (hx i).trans hr
  have hJacCont : ContinuousOn J S := (hCont l q hq).2.mono (hSub hRS)
  refine ⟨hd,hJacCont,hForm,?_⟩
  intro ε ζ hHerm hExp ξ hξ hTrans X
  obtain ⟨hCompact,hInj,hInjT,hGeom⟩ := hCover l q hq R hR hRG
  obtain ⟨hXS,hRound,hBI,hBack⟩ := hGeom ε ζ hHerm hExp ξ hξ hTrans
  have hT : ContinuousOn T S := (hCont l q hq).1.mono (hSub hRS)
  have hE : Continuous E := continuous_ginibreProductExponential
  refine ⟨hXS,?_⟩
  intro W cut hcut hZero mark hmark
  let f (x : V[k,l]) := (cut (E (T x)):ℂ)*
    Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)
  have hMat : Continuous (ginibreCyclicCoordinateMatrix (k:=k) (J:=Fin (l+1))) := by
    exact continuous_pi fun i ↦
      (ginibreHermitianCoordinateMap k).continuous.comp (ginibreAngularCoordinateSlice k i).continuous
  have hAct (x : V[k,l]) (hx : x∈S) : ContinuousAt
      (fun y : V[k,l] ↦ ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix y)) x :=
    (hAction p W q (ginibreCyclicCoordinateMatrix x) (hSub hRA hx)).comp hMat.continuousAt
  have hf : ContinuousOn f S :=
    ((Complex.continuous_ofReal.comp_continuousOn ((hcut.comp hE).comp_continuousOn hT)).mul
      (Complex.continuous_exp.comp_continuousOn (fun x hx ↦ (hAct x hx).continuousWithinAt))).mul
      (hmark.comp hE.continuousOn (mapsTo_image E S))
  have hInterior (x : V[k,l]) (hx : x∈S) (hn : f x≠0) :
      E x∈interior (E '' S) ∧ E (T x)∈interior (E '' (T '' S)) := by
    have he (i : Fin (l+1)) : ginibreAngularStepEnergy (E (T x) i)<ε := by
      by_contra hi
      exact hn (by unfold f; rw [hZero _ ⟨i,le_of_not_gt hi⟩,Complex.ofReal_zero,zero_mul,zero_mul])
    exact ⟨(hBack x hx he).2,hBI he⟩
  obtain ⟨F,G,hF,hG,hSF,hSG,hOn,hEq⟩ :=
    hTests l q hq S hCompact (hSub hRC) hT hJacCont hJ hInj hInjT f hf hInterior
  refine ⟨F,G,hF,hG,hSF,fun x hx ↦ (hOn x hx).1,?_,hEq⟩
  intro u
  by_cases hu : ∀ i, ginibreAngularStepEnergy (u i)<ε
  · have hMatX : ginibreCyclicCoordinateMatrix (X u)=ξ u := by
      funext i
      exact ginibreCyclicCoordinateMatrix_encode _ (fun j ↦ (hξ u j).1) i
    have hRound' : E (T (X u))=u := hRound u hu
    calc
      _ = G (E (T (X u))) := congrArg G hRound'.symm
      _ = f (X u)/(J (X u):ℂ) := (hOn (X u) (hXS u)).2
      _ = _ := by unfold f; rw [hRound',hMatX]; ring
  · obtain ⟨i,hi⟩ : ∃ i, ε≤ginibreAngularStepEnergy (u i) := by
      simpa only [not_forall,not_lt] using hu
    have he := hZero u ⟨i,hi⟩
    rw [he,Complex.ofReal_zero,zero_mul,zero_mul]
    by_cases hy : u∈E '' (T '' S)
    · obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hy
      rw [(hOn x hx).2]
      unfold f
      rw [he,Complex.ofReal_zero,zero_mul,zero_mul,zero_div]
    · exact Function.support_subset_iff'.mp hSG u hy


set_option maxHeartbeats 5200000 in
theorem exists_ginibreClosedAngularCutoffTransport (k : ℕ) (hk : 0<k)
    {qMax RMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hRMax : 0<RMax) :
    ∃ R C : ℝ, 0<R ∧ R≤RMax ∧ 0<C ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      0<d ∧ ContinuousOn J S ∧
      (∀ x∈S, ∃ e : ℝ, |e|≤C*∑ i, ginibreHilbertSchmidtSq (ginibreCyclicCoordinateMatrix x i) ∧
        J x=d*Real.exp e) ∧
      ∀ ε : ℝ, 0<ε → ∀ ζ : G[k] → M[k], (∀ v, (ζ v).IsHermitian) →
      (∀ v, ginibreAngularStepEnergy v<ε → ginibreMatrixExponential (Complex.I • ζ v)=v.val) →
      ∀ ξ : (Fin (l+1) → G[k]) → (Fin (l+1) → M[k]),
      (∀ u i, (ξ u i).IsHermitian ∧ ‖ξ u i‖≤R/2) →
      (∀ u, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ u)=ζ ∘ u) →
      let X (u : Fin (l+1) → G[k]) := ginibreCyclicCoordinateEncode (ξ u)
      (∀ u, X u∈S) ∧ ∀ W : ℝ,
      ∃ F G : (Fin (l+1) → G[k]) → ℂ, Continuous F ∧ Continuous G ∧
        F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (T x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        (∀ u, G u=(ginibreAngularHeatCutoff ε u:ℂ)*
          (Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ξ u))/(J (X u):ℂ))) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
          ∫ x : Fin l → G[k], G (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k]) := by
  obtain ⟨R,C,hR,hRMax',hC,h⟩ := exists_ginibreClosedAngularTestTransport k hk hq₀ hq₁ hRMax
  refine ⟨R,C,hR,hRMax',hC,?_⟩
  intro l q hq p β₀ β₁ T J E S d
  obtain ⟨hd,hJ,hForm,hCut⟩ := h l q hq
  refine ⟨hd,hJ,hForm,?_⟩
  intro ε hε ζ hHerm hExp ξ hξ hTrans X
  obtain ⟨hXS,hTest⟩ := hCut ε ζ hHerm hExp ξ hξ hTrans
  refine ⟨hXS,fun W ↦ ?_⟩
  let cut := ginibreAngularHeatCutoff (k:=k) (I:=Fin (l+1)) ε
  obtain ⟨F,G,hF,hG,hSupp,hFOn,hGOn,hEq⟩ := hTest W cut
    (continuous_ginibreAngularHeatCutoff ε)
    (fun u ⟨i,hi⟩ ↦ ginibreAngularHeatCutoff_eq_zero hε u i hi) (fun _ ↦ 1) continuousOn_const
  refine ⟨F,G,hF,hG,hSupp,?_,?_,hEq⟩
  · simpa only [mul_one,cut] using hFOn
  · simpa only [mul_one,cut] using hGOn

end NHBandPoisson
