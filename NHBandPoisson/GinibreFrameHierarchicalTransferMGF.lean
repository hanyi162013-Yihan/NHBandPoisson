module

public import NHBandPoisson.GinibreFrameClosedTransferRecursion
public import NHBandPoisson.GinibreFrameHierarchicalLaw

/-! Iterating the scalar and conditional row estimates gives exponential
integrability of the transfer maximum over disjoint intervals. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

private theorem lintegral_exp_le_of_integral_exp_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {r : ℝ} (hI : Integrable (fun x ↦ Real.exp (f x)) μ)
    (h : (∫ x, Real.exp (f x) ∂μ)≤Real.exp r) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ)≤ENNReal.ofReal (Real.exp r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

private theorem ofReal_exp_add (a b : ℝ) :
    ENNReal.ofReal (Real.exp (a+b))=ENNReal.ofReal (Real.exp a)*ENNReal.ofReal (Real.exp b) := by
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg a)]

theorem exists_lintegral_exp_ginibreFrameFrozenTransferSupport_le {δ : ℝ} (hδ : 0<δ) (k : ℕ) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W)
        (a : Fin n → ℝ) (x : Fin n → HermitianMatrixCoordinates k)
        (j : ℕ) {t : ℝ}, 0≤t →
          let K := ginibreCyclicComplexRowCovariance n q W
          let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
          let μ := ginibreFrameConditionedRowKernel K hK (a,x)
          let h := (n+1:ℝ)/W
          let γ := (k+1:ℝ)*Real.sqrt (k:ℝ)
          let F := ginibreFrameFrozenIntervalSupport a x j ∘ ginibreFrameFullConditionedRowSiteReadout a x
          (∫⁻ w, ENNReal.ofReal (Real.exp (t*γ*F w)) ∂μ)≤
            ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  obtain ⟨C,hC,hExp⟩ := exists_integral_exp_ginibreFrameFrozenIntervalSupport_le k
  let α := 3/(2*min (2/3:ℝ) (2*δ))
  have hα : 0≤α := by unfold α; positivity
  let γ := (k+1:ℝ)*Real.sqrt (k:ℝ)
  have hγ : 0≤γ := by unfold γ; positivity
  refine ⟨C*γ*Real.sqrt α,Real.pi^2/8*γ^2*α,by positivity,by positivity,?_⟩
  intro n q W hq hBulk hW a x j t ht K hK μ h γ' F
  have hg : 0≤t*γ := mul_nonneg ht hγ
  obtain ⟨hI,hM⟩ := (hExp hq hδ hBulk hW a x j).2 hg
  refine (lintegral_exp_le_of_integral_exp_le hI hM).trans_eq ?_
  have hScale : (n+1:ℝ)*(3/(2*min (2/3:ℝ) (2*δ)*W))=α*h := by
    unfold α h
    ring
  rw [hScale,Real.sqrt_mul hα]
  congr 2
  ring

theorem exists_lintegral_exp_ginibreFrameHierarchicalTransfer_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧
      ∀ {n : ℕ} {q W : ℝ} (hq : 0≤q) (hBulk : q≤1-δ) (hW : 0<W) (j : ℕ) {t : ℝ}, 0≤t →
        let hK := (ginibreCyclicComplexRowCovariance_bounds hq hδ hBulk hW n).1
        let μ := ginibreFrameHierarchicalLaw n q W hK k
        let h := (n+1:ℝ)/W
        (∫⁻ x, ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog j x)) ∂μ)≤
          ENNReal.ofReal (Real.exp (A*t*j*Real.sqrt h+B*t^2*h)) := by
  induction k with
  | zero =>
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro n q W hq hBulk hW j t ht hK μ h
    simp only [ginibreFrameClosedDisjointTransferLog_rankZero,mul_zero,Real.exp_zero,
      ENNReal.ofReal_one,lintegral_const,measure_univ,mul_one]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp_iff.mpr
    positivity
  | succ k ih =>
    obtain ⟨A,B,hA,hB,hLower⟩ := ih
    obtain ⟨C,hC,D,hD,hDiag⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le hδ hδ'
    obtain ⟨E,F,hE,hF,hRow⟩ := exists_lintegral_exp_ginibreFrameFrozenTransferSupport_le hδ k
    refine ⟨2*A+C+E,4*B+D+F,by positivity,by positivity,?_⟩
    intro n q W hq hBulk hW j t ht hK μ h
    let ν := ginibreFrameHierarchicalLaw n q W hK k
    let νd := ginibreScalarTangentFreeLaw n q W
    let κ := ginibreFrameConditionedRowKernel (k:=k) (ginibreCyclicComplexRowCovariance n q W) hK
    let γ := (k+1:ℝ)*Real.sqrt (k:ℝ)
    let H := ginibreFrameClosedDisjointTransferLog (n:=n) (k:=k) j
    let g (x : Fin n → HermitianMatrixCoordinates k) := ENNReal.ofReal (Real.exp ((2*t)*H x))
    let d (a : Fin n → ℝ) := ENNReal.ofReal (Real.exp (t*ginibreScalarDiagonalIntervalSupport j a))
    let R := ENNReal.ofReal (Real.exp (E*t*j*Real.sqrt h+F*t^2*h))
    let Dl := ENNReal.ofReal (Real.exp (C*t*j*Real.sqrt h+D*t^2*h))
    let Ll := ENNReal.ofReal (Real.exp (A*(2*t)*j*Real.sqrt h+B*(2*t)^2*h))
    have hg : Measurable g := (Real.measurable_exp.comp
      ((measurable_ginibreFrameClosedDisjointTransferLog j).const_mul (2*t))).ennreal_ofReal
    obtain ⟨hdI,hdM⟩ := hDiag n hq hBulk hW j ht
    have hd : (∫⁻ a, d a ∂νd)≤Dl := lintegral_exp_le_of_integral_exp_le hdI hdM
    have hdm : AEMeasurable d νd := hdI.aemeasurable.ennreal_ofReal
    have hel : (∫⁻ x, g x ∂ν)≤Ll := hLower hq hBulk hW j (by positivity)
    have hm : Measurable (fun y : Fin n → HermitianMatrixCoordinates (k+1) ↦
        ENNReal.ofReal (Real.exp (t*ginibreFrameClosedDisjointTransferLog j y))) :=
      (Real.measurable_exp.comp
        ((measurable_ginibreFrameClosedDisjointTransferLog j).const_mul t)).ennreal_ofReal
    rw [show μ=ginibreFrameHierarchicalLaw n q W hK (k+1) from rfl,
      lintegral_ginibreFrameHierarchicalLaw_succ q W hK hm]
    calc
      _ ≤ ∫⁻ x, g x*(Dl*R) ∂ν := by
        apply lintegral_mono
        intro x
        calc
          _ ≤ ∫⁻ a, g x*(d a*R) ∂νd := by
            apply lintegral_mono
            intro a
            let S (w : Fin n → Fin k → ℂ) := ginibreFrameFrozenIntervalSupport a x j
              (ginibreFrameFullConditionedRowSiteReadout a x w)
            let u (w : Fin n → Fin k → ℂ) := ENNReal.ofReal (Real.exp (t*γ*S w))
            have hu : AEMeasurable u (κ (a,x)) := by
              obtain ⟨M,hM,hAux⟩ := exists_integral_exp_ginibreFrameFrozenIntervalSupport_le k
              exact ((hAux hq hδ hBulk hW a x j).2 (show 0≤t*γ by unfold γ; positivity)).1.aemeasurable.ennreal_ofReal
            calc
              _ ≤ ∫⁻ w, (g x*d a)*u w ∂κ (a,x) := by
                apply lintegral_mono
                intro w
                have hLe := mul_le_mul_of_nonneg_left
                  (ginibreFrameClosedDisjointTransferLog_assemble_le x a w j) ht
                have hEx : t*ginibreFrameClosedDisjointTransferLog j (ginibreFrameRankAssemble x a w)≤
                    (2*t)*H x+t*ginibreScalarDiagonalIntervalSupport j a+t*γ*S w := by
                  change t*ginibreFrameClosedDisjointTransferLog j (ginibreFrameRankAssemble x a w)≤
                    t*(2*H x+ginibreScalarDiagonalIntervalSupport j a+γ*S w) at hLe
                  exact hLe.trans_eq (by ring)
                refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hEx)).trans_eq ?_
                rw [ofReal_exp_add,ofReal_exp_add]
              _ = (g x*d a)*(∫⁻ w, u w ∂κ (a,x)) := lintegral_const_mul'' _ hu
              _ ≤ (g x*d a)*R := mul_le_mul' le_rfl (hRow hq hBulk hW a x j ht)
              _ = g x*(d a*R) := mul_assoc _ _ _
          _ = g x*((∫⁻ a, d a ∂νd)*R) := by
            rw [lintegral_const_mul'' _ (hdm.mul_const R),lintegral_mul_const'' _ hdm]
          _ ≤ g x*(Dl*R) := by gcongr
      _ = (∫⁻ x, g x ∂ν)*(Dl*R) := lintegral_mul_const _ hg
      _ ≤ Ll*(Dl*R) := mul_le_mul' hel le_rfl
      _ = _ := by
        unfold Ll Dl R
        rw [← ofReal_exp_add,← ofReal_exp_add]
        congr 2
        ring

end NHBandPoisson
