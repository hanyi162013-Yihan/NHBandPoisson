module

public import NHBandPoisson.CrossoverSchurPinBulkOffChart
public import NHBandPoisson.CrossoverSchurPinTruePartition
public import NHBandPoisson.CrossoverSchurPinPhysicalTail

/-! Transport and rotational invariance of the actual translated pin
before any integration over its upper coordinate. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix Set
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U" => ComplexUnitary (Fin 2)
local notation "X[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))
local notation "Y[" l "]" => (Fin l → HermitianMatrixCoordinates 2)

def crossoverSchurPinBulkTrueDensity (l W : ℕ) (a z v : ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a !![z,v;0,-z] x))
    ∂ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)

def crossoverSchurPinBulkOrbital (l W : ℕ) (a z : ℂ) (D : Set ℂ) (x : X[l]) : ℝ≥0∞ :=
  ∫⁻ u : U, ∫⁻ v in D, ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a
    (crossoverSchurPinRotatedSource u z (-z) v) x)) ∂volume ∂complexUnitaryHaar (Fin 2)

theorem measurable_crossoverSchurPinBulkWeight (l W : ℕ) (a : ℂ) :
    Measurable (fun p : M × X[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a p.1 p.2))) := by
  let T (p : M × X[l]) := a • (1:M)+(crossoverSchurPinMicroScale l W:ℂ) • p.1
  have hT : Measurable T := by
    let e : ℂ := crossoverSchurPinMicroScale l W
    have he : Continuous (fun p : M × X[l] ↦ e) := continuous_const
    have hA : Continuous (fun p : M × X[l] ↦ a • (1:M)) := continuous_const
    exact (hA.add (he.smul (continuous_fst : Continuous (Prod.fst : M × X[l] → M)))).measurable
  let f (p : X[l] × M) := ginibreRingPhysicalSchurCost p.1 p.2
  have hm : Measurable f := measurable_ginibreRingPhysicalSchurCost
  have hC : Measurable (fun p : M × X[l] ↦ ginibreRingPhysicalSchurCost p.2 (T p)) :=
    Measurable.comp (g:=f) (f:=fun p : M × X[l] ↦ (p.2,T p)) hm (measurable_snd.prodMk hT)
  have hI : Measurable (fun p : M × X[l] ↦ ginibreRingPhysicalSchurCost p.2 1) :=
    Measurable.comp (g:=f) (f:=fun p : M × X[l] ↦ (p.2,(1:M))) hm (measurable_snd.prodMk measurable_const)
  exact ((hC.sub (hI.const_mul (‖a‖^2))).const_mul (-(W:ℝ))).exp.ennreal_ofReal

theorem measurable_crossoverSchurPinBulkRotatedWeight (l W : ℕ) (a z : ℂ) :
    Measurable (fun p : (U × ℂ) × X[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a
      (crossoverSchurPinRotatedSource p.1.1 z (-z) p.1.2) p.2))) := by
  exact Measurable.comp (g:=fun p : M × X[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a p.1 p.2)))
    (f:=fun p : (U × ℂ) × X[l] ↦ (crossoverSchurPinRotatedSource p.1.1 z (-z) p.1.2,p.2))
    (measurable_crossoverSchurPinBulkWeight l W a)
    (((continuous_crossoverSchurPinRotatedSource z (-z)).measurable.comp measurable_fst).prodMk measurable_snd)

theorem measurable_crossoverSchurPinBulkOrbital (l W : ℕ) (a z : ℂ) (D : Set ℂ) :
    Measurable (crossoverSchurPinBulkOrbital l W a z D) := by
  let H (p : (U × ℂ) × X[l]) := ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a
    (crossoverSchurPinRotatedSource p.1.1 z (-z) p.1.2) p.2))
  have h : Measurable H := measurable_crossoverSchurPinBulkRotatedWeight l W a z
  let ν := (volume : Measure ℂ).restrict D
  have h' : Measurable (fun p : (X[l] × U) × ℂ ↦ H ((p.1.2,p.2),p.1.1)) :=
    h.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  exact (h'.lintegral_prod_right' (ν:=ν)).lintegral_prod_right' (ν:=complexUnitaryHaar (Fin 2))

theorem measurable_crossoverSchurPinBulkTrueDensity (l W : ℕ) (a z : ℂ) :
    Measurable (crossoverSchurPinBulkTrueDensity l W a z) := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  have h := Measurable.comp (g:=fun p : M × X[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a p.1 p.2)))
    (f:=fun p : ℂ × X[l] ↦ ((!![z,p.1;0,-z]:M),p.2)) (measurable_crossoverSchurPinBulkWeight l W a)
    (((continuous_crossoverSchurPinUpperMarks z (-z)).measurable.comp measurable_fst).prodMk measurable_snd)
  exact h.lintegral_prod_right' (ν:=μ)

set_option maxHeartbeats 1200000 in
theorem lintegral_crossoverSourcePositiveShiftedExponent_unitary {l W : ℕ} (hW : 0<W) (hL : 3≤l+1)
    (a : ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ) (u : U) (T : M) :
    let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)
    (∫⁻ x, ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a (u.valᴴ*T*u.val) x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a T x)) ∂μ := by
  intro μ
  let G := Fin (l+1) → M
  let B (x : X[l]) := ginibreNormalizeSchurMassField (anchoredConeField (ginibreFrameClosedAnchoredReadout x))
  let R (F : G) : G := fun i ↦ u.val*F i*u.valᴴ
  let e : ℂ := crossoverSchurPinMicroScale l W
  let A := a • (1:M)+e • T
  let g (F : G) := ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibreSchurMassCost F A-‖a‖^2*ginibreSchurMassCost F 1)))
  have hf (S : M) : Measurable (fun F : G ↦ ginibreSchurMassCost F S) :=
    Measurable.comp (g:=fun p : G × M ↦ ginibreSchurMassCost p.1 p.2) (f:=fun F : G ↦ (F,S))
      measurable_ginibreSchurMassCost (measurable_id.prodMk measurable_const)
  have hg : Measurable g := (((hf A).sub ((hf 1).const_mul _)).const_mul _).exp.ennreal_ofReal
  have h := lintegral_ginibreFrameNormalizedTrueGram_unitary (k:=1) (l:=l) W (sq_nonneg ‖a‖) hδ hδ' hBulk hW u g hg
  have hC (S : M) (x : X[l]) : ginibreRingPhysicalSchurCost x S = ginibreSchurMassCost (B x) S :=
    (ginibreSchurMassCost_eq_physicalSchurCost hL x S).symm
  have ha : u.valᴴ*A*u.val = a • (1:M)+e • (u.valᴴ*T*u.val) := by
    simp only [A,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,complexUnitary_conjTranspose_mul]
  have hI : u.valᴴ*(1:M)*u.val=1 := by rw [Matrix.mul_one,complexUnitary_conjTranspose_mul]
  calc
    _ = ∫⁻ x, g (R (B x)) ∂μ := by
      apply lintegral_congr
      intro x
      change ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibreRingPhysicalSchurCost x (a • (1:M)+e • (u.valᴴ*T*u.val))-
        ‖a‖^2*ginibreRingPhysicalSchurCost x 1))) = _
      have hr (D : M) : ginibreSchurMassCost (R (B x)) D =
          ginibreSchurMassCost (B x) (u.valᴴ*D*u.val) := (ginibreSchurMassCost_unitary u (B x) D).symm
      unfold g
      rw [hr A,hr 1,ha,hI,hC,hC]
    _ = ∫⁻ x, g (B x) ∂μ := h
    _ = _ := lintegral_congr (fun x ↦ by
      dsimp only [g]
      change _ = ENNReal.ofReal (Real.exp (-(W:ℝ)*(ginibreRingPhysicalSchurCost x A-‖a‖^2*ginibreRingPhysicalSchurCost x 1)))
      rw [hC,hC])

set_option maxHeartbeats 2000000 in
theorem lintegral_crossoverSchurPinBulkTrueDensity_eq_orbital {l W : ℕ} (hW : 0<W) (hL : 3≤l+1)
    (a z : ℂ) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hBulk : ‖a‖^2≤1-δ) (D : Set ℂ) :
    (∫⁻ v in D, crossoverSchurPinBulkTrueDensity l W a z v) =
      ∫⁻ x, crossoverSchurPinBulkOrbital l W a z D x ∂ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2) := by
  let μ := ginibreFrameNormalizedTrueTangentMeasure 1 l W (‖a‖^2)
  let _ : IsFiniteMeasure μ := ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let H (p : (U × ℂ) × X[l]) := ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a
    (crossoverSchurPinRotatedSource p.1.1 z (-z) p.1.2) p.2))
  refine lintegral_eq_common_unitary_average (complexUnitaryHaar (Fin 2)) (volume.restrict D) μ
    (fun p : ℂ × X[l] ↦ ENNReal.ofReal (Real.exp (crossoverSourcePositiveShiftedExponent W a !![z,p.1;0,-z] p.2)))
    H (measurable_crossoverSchurPinBulkRotatedWeight l W a z) ?_
  exact fun u v ↦ lintegral_crossoverSourcePositiveShiftedExponent_unitary hW hL a hδ hδ' hBulk u !![z,v;0,-z]

theorem crossoverSchurPinBulkOrbitalHaarWeight_eq (l W : ℕ) (a z : ℂ) (y : Y[l]) :
    crossoverSchurPinBulkOrbitalHaarWeight l W a z y = crossoverPositiveClosedHaarWeight (k:=1) W (‖a‖^2) y *
      crossoverSchurPinBulkOrbital l W a z univ (crossoverSourcePositiveHaarChartBack y) := by
  let H := crossoverPositiveClosedHaarWeight (k:=1) W (‖a‖^2) y
  have hh : H ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold crossoverSchurPinBulkOrbitalHaarWeight crossoverSchurPinBulkOrbital
  rw [Measure.restrict_univ]
  refine (lintegral_congr (fun u ↦ lintegral_const_mul' H _ hh)).trans (lintegral_const_mul' H _ hh)

set_option maxHeartbeats 2000000 in
theorem tendsto_true_crossoverSchurPinBulkOrbital_offChart
    {δ η q₀ τ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hη : 0<η) (hq₀ : 0≤q₀) (hτ : 0<τ)
    (a : ℕ → ℂ) (hBulk : ∀ n, ‖a n‖^2≤1-δ) (hQL : Tendsto (fun n ↦ ‖a n‖^2) atTop (𝓝 q₀)) (z : ℂ)
    (l W : ℕ → ℕ) (hL : Tendsto l atTop atTop)
    (hW : ∀ n, 0<W n) (hWide : Tendsto (fun n ↦ (W n:ℝ)) atTop atTop)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ ∫⁻ x in (ginibreFrameClippingBox η)ᶜ, crossoverSchurPinBulkOrbital (l n) (W n) (a n) z univ x
      ∂ginibreFrameNormalizedTrueTangentMeasure 1 (l n) (W n) (‖a n‖^2)) atTop (𝓝 0) := by
  let q n := ‖a n‖^2
  let m n := ginibreFrameTrueTangentMeasure 1 (l n) (W n) (q n) univ
  let Z n := ginibreFrameTangentFreePartition 2 (l n) (q n) (W n)
  let A n := (ginibreFrameClippingBox (k:=1) (n:=l n) η)ᶜ
  let E n := {y : Y[l n] | crossoverSourcePositiveHaarChartBack y ∈ A n}
  let F n := crossoverSchurPinBulkOrbital (l n) (W n) (a n) z univ
  let J n := ∫⁻ y in E n, crossoverSchurPinBulkOrbitalHaarWeight (l n) (W n) (a n) z y
  have hJ : Tendsto (fun n ↦ (Z n)⁻¹*J n) atTop (𝓝 0) :=
    tendsto_crossoverSchurPinBulkOrbitalHaarWeight_offChart hδ hδ' hη hτ a hBulk z l W hL hW hWide hRatio
  obtain ⟨c,hc,hM⟩ := exists_tendsto_ginibreFrameTrueTangentMeasure_univ 1 q hq₀ hδ hδ' (fun _ ↦ sq_nonneg _)
    hBulk hQL l W hL hW hWide hτ hRatio
  have hLim : Tendsto (fun n ↦ (m n)⁻¹*((Z n)⁻¹*J n)) atTop (𝓝 0) := by
    let d := (ENNReal.ofReal (c/2))⁻¹
    have hd : d ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (half_pos hc)).ne'
    have hh : Tendsto (fun n ↦ d*((Z n)⁻¹*J n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (ENNReal.continuous_const_mul hd).continuousAt.tendsto.comp hJ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh (.of_forall fun _ ↦ zero_le)
    filter_upwards [hM.eventually_const_le ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))] with n hn
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr hn) le_rfl
  apply hLim.congr
  intro n
  have hA : MeasurableSet (A n) := (measurableSet_ginibreFrameClippingBox η).compl
  have hE : MeasurableSet (E n) := measurable_crossoverSourcePositiveHaarChartBack hA
  have hF : Measurable (F n) := measurable_crossoverSchurPinBulkOrbital _ _ _ _ _
  let R := crossoverSourcePositiveHaarChartBack (k:=2) (l:=l n)
  let T := crossoverSourcePositiveHaarChart (k:=2) (l:=l n)
  let f := (E n).indicator (F n ∘ R)
  have hf : Measurable f := (hF.comp measurable_crossoverSourcePositiveHaarChartBack).indicator hE
  have h := lintegral_crossoverSourcePositiveHaarChart_mark_eq (W n) (sq_nonneg _) hδ hδ' (hBulk n) (hW n) f hf
  let L (x : X[l n]) := ENNReal.ofReal (Real.exp (-(W n:ℝ)*ginibreFrameExactClosedRemainder (q n) x))
  have hL' : Measurable L := ((measurable_ginibreFrameExactClosedRemainder _).const_mul _).exp.ennreal_ofReal
  have hy (y : Y[l n]) : crossoverPositiveClosedHaarWeight (k:=1) (W n) (q n) y*f y =
      (E n).indicator (crossoverSchurPinBulkOrbitalHaarWeight (l n) (W n) (a n) z) y := by
    by_cases hy : y ∈ E n <;> simp [hy,f,crossoverSchurPinBulkOrbitalHaarWeight_eq,F,q,R]
  have hx (x : X[l n]) : L x*f (T x) = (A n).indicator (fun x ↦ L x*F n x) x := by
    have hback : R (T x) = x := crossoverSourcePositiveHaarChartBack_leftInverse x
    by_cases hx : x ∈ A n
    · have hmem : T x ∈ E n := by change R (T x) ∈ A n; rwa [hback]
      simp [f,hmem,hx,hback]
    · have hmem : T x ∉ E n := by change R (T x) ∉ A n; rwa [hback]
      simp [f,hmem,hx]
  change (∫⁻ y, crossoverPositiveClosedHaarWeight (k:=1) (W n) (q n) y*f y) =
    Z n*(∫⁻ x, L x*f (T x) ∂ginibreFrameQuadraticTangentMeasure 1 (l n) (q n) (W n)) at h
  simp_rw [hy,hx] at h
  rw [lintegral_indicator hE,lintegral_indicator hA] at h
  obtain ⟨h₀,h₁,_⟩ := ginibreFrameTangentFreeDensity (k:=2) (n:=l n) (W:=(W n:ℝ))
    (sq_nonneg _) hδ hδ' (hBulk n) (by exact_mod_cast hW n)
  change J n = _ at h
  rw [ginibreFrameNormalizedTrueTangentMeasure,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  congr 1
  rw [h,← mul_assoc,ENNReal.inv_mul_cancel h₀ h₁,one_mul,ginibreFrameTrueTangentMeasure_eq_quadratic_withDensity,
    restrict_withDensity hA,lintegral_withDensity_eq_lintegral_mul _ hL' hF]
  rfl

end NHBandPoisson
