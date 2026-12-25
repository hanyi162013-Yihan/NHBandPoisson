module

public import NHBandPoisson.GinibreCyclicHaarChangeOfVariables
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! The cyclic transfer is twice differentiable on a uniform angular
chart, so its Haar Jacobian varies continuously there. -/

@[expose] public noncomputable section

open Filter Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "operatorTopology" =>
  Matrix.linftyOpNormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private theorem exists_contDiffAt_ginibreHermitianLogProduct_two :
    ∃ r : ℝ, 0<r ∧ ∀ X Y : M, ‖X‖<r → ‖Y‖<r →
      ContDiffAt ℝ 2 (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) (X,Y) := by
  let : TopologicalSpace M := operatorTopology
  let g (p : M × M) :=
    ginibreMatrixExponential (Complex.I • p.1)*ginibreMatrixExponential (Complex.I • p.2)
  have hG₀ : g 0=1 := by simp [g,ginibreMatrixExponential]
  have hExp (Z : M) : ContDiffAt ℂ 2 (ginibreMatrixExponential (k:=k)) Z :=
    (NormedSpace.exp_analytic Z).contDiffAt.of_le le_top
  have hg : ContDiffAt ℂ 2 g 0 :=
    ((hExp _).comp 0 (contDiffAt_fst.const_smul Complex.I)).mul
      ((hExp _).comp 0 (contDiffAt_snd.const_smul Complex.I))
  have hLog : ContDiffAt ℂ 2 (ginibreMatrixLogNear (k:=k)) (g 0) :=
    hG₀ ▸ (ginibreMatrixLogNear_contDiffAt (k:=k)).of_le le_top
  have hC : ContDiffAt ℂ 2 (fun p : M × M ↦ ginibreHermitianLogProduct p.1 p.2) 0 :=
    ((hLog.comp 0 hg).const_smul (-Complex.I))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hC.eventually (by norm_num))
  refine ⟨r,hr,fun X Y hX hY ↦ ?_⟩
  have hp : (X,Y)∈Metric.ball (0:M × M) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hX hY
  exact (hBall (X,Y) hp).restrict_scalars ℝ

set_option maxHeartbeats 3200000 in
theorem exists_continuousOn_ginibreCyclicHaarJacobian (k₀ : ℕ) (hk : 0<k₀)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ l : ℕ, ∀ q ∈ Icc (0:ℝ) qMax,
      let prev := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let T := ginibreCyclicCoordinateTransfer (k:=k₀) prev β₀ β₁
      let J := ginibreCyclicHaarJacobian (k:=k₀) prev β₀ β₁
      let S := ginibreCyclicTransferDomain (k:=k₀) (J:=Fin (l+1)) δ
      ContinuousOn T S ∧ ContinuousOn J S := by
  obtain ⟨r,hr,hSmooth⟩ := exists_contDiffAt_ginibreHermitianLogProduct_two (k:=k₀)
  obtain ⟨B,hB,hWeights⟩ := exists_ginibreAngularIncrementWeight_abs_bound hq₀ hq₁
  obtain ⟨a,ha,hChart⟩ := Metric.eventually_nhds_iff_ball.mp
    (((contDiffAt_ginibreExponentialChartDensity (k:=k₀)).eventually (by norm_num)).and
      (eventually_ginibreExponentialChartDensity_pos (k:=k₀)))
  obtain ⟨b,hb,hReg⟩ := exists_ginibreCyclicCoordinateTransfer_regular hk hq₀ hq₁ ha
  have hB₀ : 0<B := zero_lt_one.trans_le hB
  let δ := min b (r/(2*B))
  have hδ : 0<δ := lt_min hb (by positivity)
  refine ⟨δ,hδ,fun l q hq ↦ ?_⟩
  intro p β₀ β₁ T J S
  let I := Fin k₀ × Fin k₀
  let V := Fin (l+1) × I → ℝ
  let M₀ := Matrix (Fin k₀) (Fin k₀) ℂ
  obtain ⟨hβ₀,hβ₁⟩ := hWeights q hq
  have hScale {c : ℝ} (hc : |c|≤B) {X : M₀} (hX : ‖X‖≤δ) : ‖c • X‖<r := by
    rw [norm_smul,Real.norm_eq_abs]
    have hr' := (le_div_iff₀ (show 0<2*B by positivity)).mp (min_le_right b (r/(2*B)))
    exact (mul_le_mul hc hX (norm_nonneg _) hB₀.le).trans_lt (by linarith only [hr,hr'])
  have hSub : S⊆ginibreCyclicTransferDomain (k:=k₀) b := fun x hx i ↦
    (hx i).trans (min_le_left _ _)
  have hDiff (x : V) (hx : x∈S) : ContDiffAt ℝ 2 T x := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    let f := (β₀ • (ginibreHermitianCoordinateMap k₀).comp (ginibreAngularCoordinateSlice k₀ (p i.1))).prod
      (β₁ • (ginibreHermitianCoordinateMap k₀).comp (ginibreAngularCoordinateSlice k₀ i.1))
    let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I ↦ ℝ) i.2).comp
      (ginibreHermitianCoordinateReadout k₀)
    have h := hSmooth _ _ (hScale hβ₀ (hx (p i.1))) (hScale hβ₁ (hx i.1))
    have hLocal : ContDiffAt ℝ 2 (fun z : M₀ × M₀ ↦ ginibreHermitianLogProduct z.1 z.2) (f x) := h
    exact L.contDiff.contDiffAt.comp x (hLocal.comp x f.contDiff.contDiffAt)
  refine ⟨fun x hx ↦ (hDiff x hx).continuousAt.continuousWithinAt,fun x hx ↦ ?_⟩
  obtain ⟨_,_,hS,hI⟩ := hReg l q hq
  let ρ (x : V) := ginibreAngularProductChartDensity (k:=k₀) x
  have hρ (x : V) (hx : x∈ginibreProductExponentialBox (k:=k₀) a) :
      ContinuousAt ρ x ∧ 0<ρ x := by
    have hp (i : Fin (l+1)) := hChart _ (hx i)
    refine ⟨?_,Finset.prod_pos (fun i _ ↦ (hp i).2)⟩
    have hProd (s : Finset (Fin (l+1))) : ContinuousAt (fun y : V ↦
        ∏ i ∈ s, ginibreExponentialChartDensity (ginibreAngularCoordinateSlice k₀ i y)) x := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using (continuousAt_const (y:=(1:ℝ)))
      | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact ((hp i).1.continuousAt.comp (ginibreAngularCoordinateSlice k₀ i).continuous.continuousAt).mul ih
    exact hProd Finset.univ
  have hρx := hρ x (hS (hSub hx))
  have hρy := hρ (T x) (hI ⟨x,hSub hx,rfl⟩)
  have hT := hDiff x hx
  have hFD : ContDiffAt ℝ 1 (fderiv ℝ T) x :=
    hT.fderiv_right (by norm_num)
  have hDet : ContDiffAt ℝ 1 (fun y ↦ (ginibreCyclicCoordinateJacobianMatrix (k:=k₀) p β₀ β₁ y).det) x := by
    apply contDiffAt_det_of_entries
    intro i j
    change ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ T y (Pi.single j 1) i) x
    exact (ContinuousLinearMap.proj i).contDiff.contDiffAt.comp x (hFD.clm_apply contDiffAt_const)
  exact (hDet.continuousAt.abs.mul
    ((hρy.1.comp hT.continuousAt).div hρx.1 hρx.2.ne')).continuousWithinAt

end NHBandPoisson
