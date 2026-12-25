module

public import NHBandPoisson.CrossoverConeFreePathTwoTimes

/-! The two interior Cholesky values and the terminal value are generated
by three independent increments over the three consecutive intervals. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k → ℝ) × C(unitInterval,Fin k → Fin k → ℂ)
local notation "Q[" k "]" => C(unitInterval,M[k])

private theorem measurable_crossoverThreeTimeMatrixMul {X : Type*} [MeasurableSpace X]
    {k : ℕ} {A B : X → M[k]} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x ↦ A x*B x) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun l _ ↦ hA.eval_matrix.mul hB.eval_matrix

private def crossoverAffineRelativeTime (u w : unitInterval) (huw : u<w) (hw : w<1) :
    unitInterval := by
  have huv : (u:ℝ)<(w:ℝ) := huw
  have huv₁ : (u:ℝ)<1 := huw.trans hw
  have hw₁ : (w:ℝ)<1 := hw
  exact ⟨((w:ℝ)-(u:ℝ))/(1-(u:ℝ)),(div_pos (sub_pos.mpr huv) (sub_pos.mpr huv₁)).le,
    ((div_lt_one (sub_pos.mpr huv₁)).mpr (sub_lt_sub_right hw₁ (u:ℝ))).le⟩

set_option maxHeartbeats 2600000 in
theorem map_crossoverFreeCholeskyState_threeTimes_terminal {T : ℝ} (hT : 0<T)
    (v : ℕ → ℝ) (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
    let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
    let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
    (crossoverFreeCholeskyState hT v k : Measure X[k+1]).map
      (fun x ↦ (x.2 u,x.2 w,x.2 1)) =
      ((crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1]).prod
        ((crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1]).prod
          (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1]))).map
        (fun p ↦ (p.1,p.1*p.2.1,p.1*(p.2.1*p.2.2))) := by
  intro S R U hS hR hU
  let t := crossoverAffineRelativeTime u w huw hw
  let hu₁ := huw.trans hw
  let hV : 0<T*(1-(u:ℝ)) := mul_pos hT (sub_pos.mpr hu₁)
  have hSub : 0<1-(u:ℝ) := sub_pos.mpr hu₁
  have huw' : (u:ℝ)<(w:ℝ) := huw
  have hw' : (w:ℝ)<1 := hw
  have ht₀ : 0<t := by
    change 0 < ((w:ℝ)-(u:ℝ))/(1-(u:ℝ))
    exact div_pos (sub_pos.mpr huw') hSub
  have ht₁ : t<1 := by
    change ((w:ℝ)-(u:ℝ))/(1-(u:ℝ)) < 1
    exact (div_lt_one hSub).mpr (sub_lt_sub_right hw' (u:ℝ))
  have hdt : (1-(u:ℝ))*(t:ℝ)=(w:ℝ)-(u:ℝ) := by
    change (1-(u:ℝ))*(((w:ℝ)-(u:ℝ))/(1-(u:ℝ)))=(w:ℝ)-(u:ℝ)
    rw [mul_comm,div_mul_cancel₀ _ hSub.ne']
  have htw : crossoverAffineTime u 1 hu₁.le t = w := by
    apply Subtype.ext
    change (1-(u:ℝ))*(t:ℝ)+(u:ℝ)=(w:ℝ)
    rw [hdt]
    ring
  have htR : T*(1-(u:ℝ))*((t:ℝ)-0)=R := by
    rw [sub_zero,mul_assoc,hdt]
  have htU : T*(1-(u:ℝ))*(1-(t:ℝ))=U := by
    rw [mul_assoc,mul_sub,mul_one,hdt]
    unfold U
    ring
  let A := crossoverCholeskyStateRebase (k+1) 0 (crossoverAffineTime 0 u hu₀.le)
  let B := crossoverCholeskyStateRebase (k+1) u (crossoverAffineTime u 1 hu₁.le)
  let E₁ (x : X[k+1]) : M[k+1] := x.2 1
  let E₂ (x : X[k+1]) : M[k+1] × M[k+1] := (x.2 t,x.2 1)
  let F (x : X[k+1]) := (A x,B x)
  let J (p : M[k+1] × M[k+1] × M[k+1]) := (p.1,p.1*p.2.1,p.1*p.2.2)
  let L (p : M[k+1] × M[k+1]) := (p.1,p.1*p.2)
  let G (x : X[k+1]) : M[k+1] × M[k+1] × M[k+1] := (x.2 u,x.2 w,x.2 1)
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let μL := (crossoverFreeCholeskyState hS v k : Measure X[k+1])
  let μR := (crossoverFreeCholeskyState hV v k : Measure X[k+1])
  let νR := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let νU := (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1])
  have hEval (s : unitInterval) : Measurable (fun x : X[k+1] ↦ (x.2 s : M[k+1])) :=
    ((continuous_eval_const s).comp continuous_snd).measurable
  have hE₁ : Measurable E₁ := hEval 1
  have hE₂ : Measurable E₂ := (hEval t).prodMk (hEval 1)
  have hF : Measurable F := ((continuous_crossoverCholeskyStateRebase (k+1) 0 _).prodMk
    (continuous_crossoverCholeskyStateRebase (k+1) u _)).measurable
  have hJ : Measurable J := measurable_fst.prodMk
    ((measurable_crossoverThreeTimeMatrixMul measurable_fst (measurable_fst.comp measurable_snd)).prodMk
      (measurable_crossoverThreeTimeMatrixMul measurable_fst (measurable_snd.comp measurable_snd)))
  have hL : Measurable L := measurable_fst.prodMk
    (measurable_crossoverThreeTimeMatrixMul measurable_fst measurable_snd)
  have hCross : μ.map F = μL.prod μR := by
    simpa only [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod] using
      congrArg (fun p : ProbabilityMeasure (X[k+1] × X[k+1]) ↦ (p : Measure (X[k+1] × X[k+1])))
        (crossoverFreeCholeskyState_disjoint_affine_rebase hT v k 0 u u 1 hu₀ hu₁ le_rfl)
  have hTail : μR.map E₂ = (νR.prod νU).map L := by
    have h := map_crossoverFreeCholeskyState_pair_terminal hV v k t ht₀ ht₁
    dsimp only at h
    let ν (s : {r : ℝ // 0<r}) := (crossoverFreeCholeskyTerminalLaw s.property v k : Measure M[k+1])
    have hνR : ν ⟨_,mul_pos hV (sub_pos.mpr ht₀)⟩ = νR := by
      change ν _ = ν ⟨R,hR⟩
      apply congrArg ν
      apply Subtype.ext
      exact htR
    have hνU : ν ⟨_,mul_pos hV (sub_pos.mpr ht₁)⟩ = νU := by
      change ν _ = ν ⟨U,hU⟩
      apply congrArg ν
      apply Subtype.ext
      exact htU
    change μR.map E₂ =
      ((ν ⟨_,mul_pos hV (sub_pos.mpr ht₀)⟩).prod (ν ⟨_,mul_pos hV (sub_pos.mpr ht₁)⟩)).map L at h
    rw [h,hνR,hνU]
  have hEq : G =ᵐ[μ] J ∘ (Prod.map E₁ E₂) ∘ F := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k,
      ae_crossoverFreeCholeskyState_atIdentity hT v k] with x hx hInit
    let W (s : unitInterval) : M[k+1] := crossoverPositiveShearPathWeight (k+1) (x,s)
    have hZero : W 0=1 := (hx 0).trans hInit.2
    have hUnit : IsUnit (W u).det := isUnit_det_crossoverPositiveShearPathWeight (k+1) (x,u)
    have hFirst : E₁ (A x) = x.2 u := by
      change (W 0)⁻¹*W (crossoverAffineTime 0 u hu₀.le 1) = _
      rw [crossoverAffineTime_one,hZero,inv_one,Matrix.one_mul]
      exact hx u
    have hSecond : (E₂ (B x)).1 = (W u)⁻¹*W w := by
      change (W u)⁻¹*W (crossoverAffineTime u 1 hu₁.le t) = _
      rw [htw]
    have hThird : (E₂ (B x)).2 = (W u)⁻¹*W 1 := by
      change (W u)⁻¹*W (crossoverAffineTime u 1 hu₁.le 1) = _
      rw [crossoverAffineTime_one]
    change (x.2 u,x.2 w,x.2 1) =
      (E₁ (A x),E₁ (A x)*(E₂ (B x)).1,E₁ (A x)*(E₂ (B x)).2)
    have hCancel (s : unitInterval) : W u*((W u)⁻¹*W s)=x.2 s := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hUnit,Matrix.one_mul]
      exact hx s
    rw [hFirst,hSecond,hThird,← hx u,hCancel w,hCancel 1]
    rfl
  have hProd : (((μL.map E₁).prod (νR.prod νU)).map (Prod.map id L)) =
      (μL.map E₁).prod (μR.map E₂) := by
    calc
      _ = (((μL.map E₁).map id).prod ((νR.prod νU).map L)) :=
        (Measure.map_prod_map _ _ measurable_id hL).symm
      _ = _ := by rw [Measure.map_id,← hTail]
  change μ.map G = ((μL.map E₁).prod (νR.prod νU)).map (J ∘ Prod.map id L)
  rw [← Measure.map_map hJ (measurable_id.prodMap hL),hProd,
    Measure.map_prod_map _ _ hE₁ hE₂,← hCross,Measure.map_map (hE₁.prodMap hE₂) hF,
    Measure.map_map hJ ((hE₁.prodMap hE₂).comp hF)]
  exact Measure.map_congr hEq

set_option maxHeartbeats 1700000 in
theorem map_crossoverFreeWeylConePathLaw_threeTimes_terminal {T : ℝ} (hT : 0<T)
    (k : ℕ) (u w : unitInterval) (hu₀ : 0<u) (huw : u<w) (hw : w<1) :
    let S := T*((u:ℝ)-0)
    let R := T*((w:ℝ)-(u:ℝ))
    let U := T*(1-(w:ℝ))
    let hS : 0<S := mul_pos hT (sub_pos.mpr hu₀)
    let hR : 0<R := mul_pos hT (sub_pos.mpr huw)
    let hU : 0<U := mul_pos hT (sub_pos.mpr hw)
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    let gram (A : M[k+1]) := A*Aᴴ
    (crossoverFreeWeylConePathLaw hT k : Measure Q[k+1]).map (fun p ↦ (p u,p w,p 1)) =
      ((crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1]).prod
        ((crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1]).prod
          (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1]))).map
          (fun p ↦ (gram p.1,gram (p.1*p.2.1),gram (p.1*(p.2.1*p.2.2)))) := by
  intro S R U hS hR hU v gram
  let E (p : Q[k+1]) := (p u,p w,p 1)
  let F := crossoverCholeskyConeReadout (k+1)
  let G (x : X[k+1]) : M[k+1] × M[k+1] × M[k+1] := (x.2 u,x.2 w,x.2 1)
  let H := Prod.map gram (Prod.map gram gram)
  let J (p : M[k+1] × M[k+1] × M[k+1]) := (p.1,p.1*p.2.1,p.1*(p.2.1*p.2.2))
  let μ := (crossoverFreeCholeskyState hT v k : Measure X[k+1])
  let ν₁ := (crossoverFreeCholeskyTerminalLaw hS v k : Measure M[k+1])
  let ν₂ := (crossoverFreeCholeskyTerminalLaw hR v k : Measure M[k+1])
  let ν₃ := (crossoverFreeCholeskyTerminalLaw hU v k : Measure M[k+1])
  have hEval (t : unitInterval) : Measurable (fun x : X[k+1] ↦ (x.2 t : M[k+1])) :=
    ((continuous_eval_const t).comp continuous_snd).measurable
  have hG : Measurable G := (hEval u).prodMk ((hEval w).prodMk (hEval 1))
  have hE : Measurable E := (continuous_eval_const u).measurable.prodMk
    ((continuous_eval_const w).measurable.prodMk (continuous_eval_const (1:unitInterval)).measurable)
  have hF : Measurable F := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hg : Measurable gram := (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable
  have hH : Measurable H := hg.prodMap (hg.prodMap hg)
  have hJ : Measurable J := measurable_fst.prodMk
    ((measurable_crossoverThreeTimeMatrixMul measurable_fst (measurable_fst.comp measurable_snd)).prodMk
      (measurable_crossoverThreeTimeMatrixMul measurable_fst
        (measurable_crossoverThreeTimeMatrixMul (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd))))
  have hEq : E ∘ F =ᵐ[μ] H ∘ G := by
    filter_upwards [ae_crossoverFreeCholeskyState_fixed hT v k] with x hx
    have hQ (t : unitInterval) : F x t = gram (x.2 t) := by
      change crossoverPositiveShearPathWeight (k+1) (x,t)*(crossoverPositiveShearPathWeight (k+1) (x,t))ᴴ = _
      rw [hx t]
    exact Prod.ext (hQ u) (Prod.ext (hQ w) (hQ 1))
  have hP := map_crossoverFreeCholeskyState_threeTimes_terminal hT v k u w hu₀ huw hw
  change μ.map G = (ν₁.prod (ν₂.prod ν₃)).map J at hP
  change (μ.map F).map E = (ν₁.prod (ν₂.prod ν₃)).map (H ∘ J)
  rw [Measure.map_map hE hF,Measure.map_congr hEq,← Measure.map_map hH hG,hP,Measure.map_map hH hJ]

end NHBandPoisson
