module

public import NHBandPoisson.CrossoverCenterPhysicalClippedLikelihood
public import NHBandPoisson.CrossoverPositiveFrameContiguity
public import NHBandPoisson.CrossoverConeQuadraticBridgeLimit

/-! The positive off-chart tail allows removal of the clipping box
from the exact joint determinant probability estimate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal Matrix.Norms.Operator

namespace NHBandPoisson

local notation "U[" k "," l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "V[" k "," l "]" => (J[l]×(Fin (k+1)×Fin (k+1))→ℝ)

set_option maxHeartbeats 7650000 in
theorem tendsto_crossoverCenterTruePositive_prod_of_clipped
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,SFinite (ν n)] {B : ℝ≥0∞} (hB : B≠⊤) (hν : ∀ᶠ n in atTop,ν n univ≤B)
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ b : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (hb : 0<b)
    (hFin : ∀ n,ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤)
    (E : ∀ n,Set (Ω n×U[k,l n])) :
    let P n : Measure U[k,l n] := (crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)).normalize
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    (Tendsto (fun n ↦ ((ν n).prod ((P n).withDensity (crossoverCenterPositiveClippedLikelihood b (W n)))) (E n))
      atTop (𝓝 0)) →
    Tendsto (fun n ↦ ((ν n).prod (Q n)) (E n)) atTop (𝓝 0) := by
  intro P Q hClip
  let F n := ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n)
  let T n := ginibreFrameTrueTangentMeasure k (l n) (W n) 0
  let A n : Set U[k,l n] := ginibreFrameClippingBox b
  let L n (u : U[k,l n]) := ENNReal.ofReal (Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder 0 u))
  let P' n := (P n).withDensity (crossoverCenterPositiveClippedLikelihood b (W n))
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_ginibreFrameClippingBox b
  let : ∀ n,IsFiniteMeasure (F n) := fun n ↦ ⟨hFin n⟩
  have hT (n : ℕ) : T n=(F n).withDensity (L n) := ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity _ _ _ _
  let : ∀ n,SFinite (T n) := fun n ↦ (hT n).symm ▸ inferInstanceAs (SFinite ((F n).withDensity (L n)))
  have hRel (n : ℕ) : (T n).restrict (A n)=(F n univ) • P' n := by
    let C := crossoverQuadraticFrameArrayMeasure k (l n) 0 (W n) (hFin n)
    have hRead : F n=(F n univ) • P n := by
      change (C : Measure U[k,l n])=(_ : ℝ≥0∞) • (C.normalize : Measure U[k,l n])
      apply Measure.ext
      intro s _
      rw [Measure.smul_apply,smul_eq_mul]
      change (C : Measure U[k,l n]) s=(C : Measure U[k,l n]) univ*(C.normalize : Measure U[k,l n]) s
      simpa only [ENNReal.coe_mul,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,FiniteMeasure.ennreal_mass] using
        congrArg (fun x : ℝ≥0 ↦ (x:ℝ≥0∞)) (C.self_eq_mass_mul_normalize s)
    rw [hT n,restrict_withDensity (hA n),← withDensity_indicator (hA n)]
    calc
      _ = ((F n univ) • P n).withDensity ((A n).indicator (L n)) :=
        congrArg (fun μ : Measure U[k,l n] ↦ μ.withDensity ((A n).indicator (L n))) hRead
      _ = _ := by rw [withDensity_smul_measure]; rfl
  have hR := hRatio.eventually_le_const (show τ<τ+1 by linarith)
  have hR' : ∀ᶠ n in atTop,((l n+1:ℕ):ℝ)/(W n:ℝ)≤τ+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using hR
  have hOff : Tendsto (fun n ↦ (T n).restrict (A n)ᶜ univ) atTop (𝓝 0) := by
    refine (tendsto_lintegral_crossoverPositiveExactLikelihood_offBox k (fun _ ↦ 0) (δ:=1)
      zero_lt_one le_rfl (by positivity : 0<τ+1) hb (fun _ ↦ le_rfl)
      (fun _ ↦ by norm_num) l W hl hWidth hR').congr fun n ↦ ?_
    rw [Measure.restrict_apply_univ,hT n,withDensity_apply _ (hA n).compl]
  obtain ⟨C,hC,hFinBound⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (δ:=1)
    (H:=τ+1) zero_lt_one le_rfl k
  obtain ⟨m,hm,hMass⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ k (fun _ ↦ 0)
    (q₀:=0) (δ:=1) le_rfl zero_lt_one le_rfl (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
    tendsto_const_nhds l W hl hW hWidth hτ hRatio
  let c := (ENNReal.ofReal (m/2))⁻¹
  have hc : c≠⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hm)).ne'
  have hProd : Tendsto (fun n ↦ C*((ν n).prod (P' n)) (E n)+B*((T n).restrict (A n)ᶜ) univ) atTop (𝓝 0) := by
    have h₁ := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hClip
    have h₂ := (ENNReal.continuous_const_mul hB).continuousAt.tendsto.comp hOff
    simpa only [Function.comp_def,mul_zero,add_zero] using h₁.add h₂
  have hLimit := (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp hProd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def,mul_zero] using hLimit) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hν,hR,hMass.eventually_const_le
    (ENNReal.ofReal_lt_ofReal_iff hm |>.mpr (half_lt_self hm))] with n hn hRat hmn
  have hFinN : F n univ≤C := hFinBound (q:=0) le_rfl (by norm_num) (by exact_mod_cast hW n) hRat
  have hCoeff : (T n univ)⁻¹≤c := ENNReal.inv_le_inv.mpr hmn
  have hParts : ((ν n).prod (T n)) (E n)≤C*((ν n).prod (P' n)) (E n)+B*((T n).restrict (A n)ᶜ) univ := by
    have hp : (ν n).prod (T n)=
        (ν n).prod ((T n).restrict (A n))+(ν n).prod ((T n).restrict (A n)ᶜ) :=
      (congrArg ((ν n).prod) (Measure.restrict_add_restrict_compl (μ:=T n) (hA n))).symm.trans
        (Measure.prod_add (μ:=ν n) (ν:=(T n).restrict (A n)) ((T n).restrict (A n)ᶜ))
    rw [hp,Measure.add_apply,hRel n,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul]
    apply add_le_add (mul_le_mul' hFinN le_rfl)
    refine (measure_mono (subset_univ _)).trans ?_
    rw [← univ_prod_univ,Measure.prod_prod]
    exact mul_le_mul' hn le_rfl
  change ((ν n).prod ((T n univ)⁻¹ • T n)) (E n)≤_
  rw [Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul' hCoeff hParts

set_option maxHeartbeats 7600000 in
theorem exists_tendsto_crossoverCenterPhysicalTruePositiveDeterminant
    (k : ℕ) (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : ∀ n,0<W n)
    (hWidth : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    {τ : ℝ} (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let Ω n := J[l n]→G[k]
    let t n := 3/(2*(W n:ℝ))
    let ν n := ginibreSpectralHeatBridge (k+1) (t n) (l n)
    let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
    let c := Complex.exp ((-τ*(k+1:ℝ)^3/2:ℝ):ℂ)
    ∃ (δ : ℝ) (ζ : G[k]→M[k]) (Z : ∀ n,Ω n→V[k,l n]),
      0<δ ∧ Measurable ζ ∧ (∀ n,Measurable (Z n)) ∧
      (∀ u, ginibreAngularStepEnergy u<δ → ζ u=ginibreHermitianLogNear u.val) ∧
      (∀ n (ω : Ω n), let p := (finRotate (l n+1)).symm
        let a := ginibreAngularIncrementWeight 0
        ginibreCyclicCoordinateTransfer p a (1-a) (Z n ω)=ginibreCyclicCoordinateEncode (ζ ∘ ω)) ∧
      (∃ m A : ℝ,0≤m ∧ m<1 ∧ 0<A ∧ ∀ n (ω : Ω n) i,
        ‖ginibreCyclicCoordinateMatrix (Z n ω) i‖≤
          A*ginibreGeometricMemory (finRotate (l n+1)).symm m (fun j ↦ ‖ζ (ω j)‖) i) ∧
      ∀ b,0<b → b≤δ →
      let νU n := (ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))
      let μ n := (νU n).prod (Q n)
      let Y n (ω : Ω n) := ginibreCyclicCoordinateMatrix (Z n ω)
      let X n (u : U[k,l n]) := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout u)
      (∀ e>0, Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
        (X n z.2) (Y n z.1)-c‖}) atTop (𝓝 0)) ∧
      (∀ e>0, Tendsto (fun n ↦ μ n {z |
        ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
          e<‖crossoverCenterPhysicalEdgeRatio (X n z.2) (Y n z.1)-
            (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
              (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}) atTop (𝓝 0)) ∧
      (∃ B : ℝ≥0∞,B≠⊤ ∧ ∀ᶠ n in atTop,μ n univ≤B) ∧
      (∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
        Tendsto (fun n ↦ μ n (crossoverCenterPhysicalChartComplement
          (fun z : Ω n×U[k,l n] ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n))) atTop (𝓝 0)) ∧
      (∀ a : ∀ n,Ω n→G[k],(∀ n,Measurable (a n)) →
        ∀ e>0,Tendsto (fun n ↦ μ n {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
          (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}) atTop (𝓝 0)) := by
  intro Ω t ν Q c
  have hw (n : ℕ) : 0<(W n:ℝ) := by exact_mod_cast hW n
  have ht (n : ℕ) : 0<t n := div_pos (by norm_num) (mul_pos (by norm_num) (hw n))
  let : ∀ n,IsProbabilityMeasure (ν n) := fun n ↦ isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) (ht n) (l n)
  have hFin (n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n) univ<⊤ :=
    ginibreFrameQuadraticTangentMeasure_univ_lt_top_of_bulk k (l n) le_rfl zero_lt_one (hw n)
  obtain ⟨δ,bP,ζ,Z,hδ,hbP,hζ,hZ,hNear,hTr,hMem,H⟩ :=
    exists_tendsto_withDensity_crossoverCenterPhysicalClippedDeterminant_withMassBound
      k l hl (fun n ↦ (W n:ℝ)) hw hWidth hτ hRatio hFin
  refine ⟨δ,ζ,Z,hδ,hζ,hZ,hNear,hTr,hMem,?_⟩
  intro b hb hbδ νU μ Y X
  obtain ⟨hPhase,hSigned,⟨B,hB,hνU⟩,⟨S,hS₀,hS,hChart⟩,hLeft⟩ := H b bP hb hbδ hbP le_rfl
  let : ∀ n,SFinite (νU n) := fun n ↦ inferInstanceAs
    (SFinite ((ν n).withDensity (fun ω ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b (t n) ζ (Z n) ω))))
  refine ⟨?_,?_,?_,⟨S,hS₀,hS,?_⟩,?_⟩
  · intro e he
    let E n : Set (Ω n×U[k,l n]) := {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved (X n z.2) (Y n z.1)-c‖}
    exact tendsto_crossoverCenterTruePositive_prod_of_clipped νU hB hνU k l W hl hW hWidth hτ hRatio hbP hFin E
      (hPhase e he)
  · intro e he
    let E n : Set (Ω n×U[k,l n]) := {z |
      ∃ hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements (Z n z.1))=1,
        e<‖crossoverCenterPhysicalEdgeRatio (X n z.2) (Y n z.1)-
          (-1:ℂ)^(((k+1:ℕ):ℤ)*crossoverSourceCircleLoopWinding
            (crossoverSourceCompactDecodedTraceLoop (Z n z.1) hZ))*c‖}
    exact tendsto_crossoverCenterTruePositive_prod_of_clipped νU hB hνU k l W hl hW hWidth hτ hRatio hbP hFin E
      (hSigned e he)

  · refine ⟨B,hB,?_⟩
    filter_upwards [hνU] with n hn
    let T := ginibreFrameTrueTangentMeasure k (l n) (W n) 0
    let : SFinite (T) := by
      have h := ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity k (l n) (W n) 0
      let : IsFiniteMeasure (ginibreFrameQuadraticTangentMeasure k (l n) 0 (W n)) := ⟨hFin n⟩
      rw [show T=_ from h]
      infer_instance
    have hQ₁ : Q n univ≤1 := by
      change (((T univ)⁻¹:ℝ≥0∞) • T) univ≤1
      rw [Measure.smul_apply,smul_eq_mul]
      by_cases h₀ : T univ=0
      · simp only [h₀,mul_zero,zero_le]
      by_cases hTop : T univ=⊤
      · simp only [hTop,ENNReal.inv_top,zero_mul,zero_le]
      rw [ENNReal.inv_mul_cancel h₀ hTop]
    let : SFinite (Q n) := inferInstanceAs (SFinite ((T univ)⁻¹ • T))
    change ((νU n).prod (Q n)) univ≤B
    rw [← univ_prod_univ,Measure.prod_prod]
    exact (mul_le_mul' hn hQ₁).trans_eq (mul_one B)

  · let E n : Set (Ω n×U[k,l n]) := crossoverCenterPhysicalChartComplement
      (fun z ↦ Z n z.1) (fun z ↦ ginibreFrameQuadraticReadout z.2) (S n)
    exact tendsto_crossoverCenterTruePositive_prod_of_clipped νU hB hνU k l W hl hW hWidth hτ hRatio hbP hFin E hChart

  · intro a ha e he
    let E n : Set (Ω n×U[k,l n]) := {z | e<‖crossoverCenterPhysicalEdgeRatioPhaseRemoved
      (X n z.2) (crossoverCenterPhysicalAngularLog (a n z.1) (Z n z.1))-c‖}
    exact tendsto_crossoverCenterTruePositive_prod_of_clipped νU hB hνU k l W hl hW hWidth hτ hRatio hbP hFin E
      (hLeft a ha e he)

end NHBandPoisson
