module

public import NHBandPoisson.CrossoverCoupledFramePairMoments
public import NHBandPoisson.CrossoverBulkPositiveReferenceLaw
public import NHBandPoisson.CrossoverSourcePositiveDefectPhysical

/-! The closed positive frame field has uniformly bounded moments
after the physical width rescaling. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

def crossoverCenterClosedFrameSize {k l : ℕ} (z : Pair[l,k]) (i : J[l]) : ℝ :=
  ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates z.1 i)

theorem crossoverCenterClosedFrameSize_nonneg {k l : ℕ} (z : Pair[l,k]) (i : J[l]) :
    0≤crossoverCenterClosedFrameSize z i :=
  ginibreFrameCoordinateSize_nonneg _

theorem measurable_crossoverCenterClosedFrameSize (k l : ℕ) (i : J[l]) :
    Measurable (fun z : Pair[l,k] ↦ crossoverCenterClosedFrameSize z i) := by
  have hX : Measurable (fun z : Pair[l,k] ↦ hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.1 i)) :=
    (continuous_hermitianMatrixOfCoordinates _).measurable.comp
      ((measurable_pi_apply i).comp (measurable_ginibreFrameCloseCoordinates.comp measurable_fst))
  unfold crossoverCenterClosedFrameSize ginibreFrameCoordinateSize ginibreComplexFrobeniusSq
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun a _ ↦
    (Finset.measurable_sum _ fun b _ ↦ (((measurable_pi_apply a).comp
      (measurable_pi_apply b)).comp hX).norm.pow_const (2:ℕ)))

set_option maxHeartbeats 5400000 in
theorem exists_integral_crossoverBulkClosedFrameSize_power_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0≤C ∧ ∀ (l : ℕ), 1≤l → ∀ {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      let ρ := crossoverHierarchicalFrameCoupling l q W (k+1)
      let E (z : Pair[l,k]) := ∑ i, (crossoverCenterClosedFrameSize z i)^p
      Integrable E ρ ∧ (∫ z,E z ∂ρ)≤C*(l+1:ℝ)/(Real.sqrt W)^p := by
  obtain ⟨B,hB,H⟩ := exists_integral_crossoverCoupledFramePairPow_le hδ hδ₁ (k+1) p hp
  let d := 2*Real.sqrt (Fintype.card (GinibreHermitianComponent (k+1)):ℝ)
  have hd : 0≤d := by unfold d; positivity
  refine ⟨B*d^p,by positivity,?_⟩
  intro l hl q W hq hBulk hW ρ E
  let s := Real.sqrt W
  have hs : 0<s := Real.sqrt_pos.mpr hW
  have hSite (i : J[l]) :
      Integrable (fun z : Pair[l,k] ↦ (crossoverCenterClosedFrameSize z i)^p) ρ ∧
        (∫ z : Pair[l,k],(crossoverCenterClosedFrameSize z i)^p ∂ρ)≤(B*d^p)/(s^p) := by
    obtain ⟨hf,_,hBfg⟩ := H hl hq hBulk hW i i
    let f (z : Pair[l,k]) := ‖s • (ginibreFrameCloseCoordinates z.1 i,ginibreFrameCloseCoordinates z.1 i)‖^p
    have hfi : Integrable f ρ := hf
    have hF : (∫ z,f z ∂ρ)≤B := hBfg.trans' (le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity))
    have hPoint (z : Pair[l,k]) : (crossoverCenterClosedFrameSize z i)^p≤(d/s)^p*f z := by
      have hx := ginibreFrameCoordinateSize_le_two_sqrt_card_mul_norm (ginibreFrameCloseCoordinates z.1 i)
      have hEq : ‖s • (ginibreFrameCloseCoordinates z.1 i,ginibreFrameCloseCoordinates z.1 i)‖=
          s*‖ginibreFrameCloseCoordinates z.1 i‖ := by
        rw [norm_smul,Real.norm_of_nonneg hs.le,Prod.norm_def,max_self]
      change (crossoverCenterClosedFrameSize z i)^p≤_
      change _≤(d/s)^p*‖s • (ginibreFrameCloseCoordinates z.1 i,ginibreFrameCloseCoordinates z.1 i)‖^p
      rw [← mul_pow,hEq,← mul_assoc,div_mul_cancel₀ d hs.ne']
      exact pow_le_pow_left₀ (crossoverCenterClosedFrameSize_nonneg z i) hx p
    have hI := hfi.const_mul ((d/s)^p)
    have hInt : Integrable (fun z : Pair[l,k] ↦ (crossoverCenterClosedFrameSize z i)^p) ρ :=
      hI.mono' ((measurable_crossoverCenterClosedFrameSize k l i).pow_const p).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (crossoverCenterClosedFrameSize_nonneg z i) _)]
          exact hPoint z)
    refine ⟨hInt,(integral_mono hInt hI hPoint).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hF (pow_nonneg (div_nonneg hd hs.le) _)).trans_eq (by rw [div_pow]; ring)
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hSite i).1),?_⟩
  unfold E
  rw [integral_finsetSum _ (fun i _ ↦ (hSite i).1)]
  calc
    _ ≤ ∑ _ : J[l],(B*d^p)/s^p := Finset.sum_le_sum fun i _ ↦ (hSite i).2
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,s]; ring

set_option maxHeartbeats 5400000 in
theorem exists_integral_crossoverCenterClosedFrameSize_power_le (k p : ℕ) (hp : 0<p) :
    ∃ C : ℝ, 0≤C ∧ ∀ (l : ℕ), 1≤l → ∀ {W : ℝ}, 0<W →
      let ρ := crossoverHierarchicalFrameCoupling l 0 W (k+1)
      let E (z : Pair[l,k]) := ∑ i, (crossoverCenterClosedFrameSize z i)^p
      Integrable E ρ ∧ (∫ z,E z ∂ρ)≤C*(l+1:ℝ)/(Real.sqrt W)^p :=
  exists_integral_crossoverBulkClosedFrameSize_power_le zero_lt_one le_rfl k p hp |>.imp
    (fun C ⟨hC,h⟩ ↦ ⟨hC,fun l hl _ hW ↦ h l hl le_rfl (by norm_num) hW⟩)

set_option maxHeartbeats 6500000 in
theorem exists_crossoverCenterClosedFrame_clip_and_energy
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    ∃ (R : ℕ→ℝ) (C : ℝ), (∀ n,0≤R n) ∧ Tendsto R atTop (𝓝 0) ∧ 0≤C ∧
      Tendsto (fun n ↦ (ρ n).real {z : Pair[l n,k] | ∃ i,R n<crossoverCenterClosedFrameSize z i})
        atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        Integrable (fun z : Pair[l n,k] ↦ ∑ i,(crossoverCenterClosedFrameSize z i)^2) (ρ n) ∧
        (∫ z : Pair[l n,k],∑ i,(crossoverCenterClosedFrameSize z i)^2 ∂ρ n)≤C := by
  intro ρ
  let s n := Real.sqrt (W n)
  let a n := Real.sqrt (s n)
  let R n := (a n)⁻¹
  have hs (n : ℕ) : 0<s n := Real.sqrt_pos.mpr (hW n)
  have ha (n : ℕ) : 0<a n := Real.sqrt_pos.mpr (hs n)
  have hR (n : ℕ) : 0<R n := inv_pos.mpr (ha n)
  have hs₂ (n : ℕ) : (s n)^2=W n := Real.sq_sqrt (hW n).le
  have ha₂ (n : ℕ) : (a n)^2=s n := Real.sq_sqrt (hs n).le
  have hR₀ : Tendsto R atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hWidth))
  obtain ⟨B,hB,H₂⟩ := exists_integral_crossoverCenterClosedFrameSize_power_le k 2 (by decide)
  obtain ⟨D,_,H₈⟩ := exists_integral_crossoverCenterClosedFrameSize_power_le k 8 (by decide)
  refine ⟨R,B*(τ+1),(fun n ↦ (hR n).le),hR₀,by positivity,?_,?_⟩
  · have hRate : Tendsto (fun n ↦ (D*((l n+1:ℝ)/W n))*(W n)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using (hRatio.const_mul D).mul (tendsto_inv_atTop_zero.comp hWidth)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hRate
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    let _ : IsProbabilityMeasure (ρ n) := isProbabilityMeasure_crossoverHierarchicalFrameCoupling
      (l n) 0 (W n)
      (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
      (k+1)
    let E (z : Pair[l n,k]) := ∑ i,(crossoverCenterClosedFrameSize z i)^8
    have hE₀ (z : Pair[l n,k]) : 0≤E z := Finset.sum_nonneg fun i _ ↦
      pow_nonneg (crossoverCenterClosedFrameSize_nonneg z i) _
    obtain ⟨hE,hMean⟩ := H₈ (l n) hn (hW n)
    have hSub : {z : Pair[l n,k] | ∃ i,R n<crossoverCenterClosedFrameSize z i}⊆{z | (R n)^8≤E z} := by
      rintro z ⟨i,hi⟩
      exact (pow_le_pow_left₀ (hR n).le hi.le 8).trans (Finset.single_le_sum
        (fun j _ ↦ pow_nonneg (crossoverCenterClosedFrameSize_nonneg z j) _) (Finset.mem_univ i))
    refine (measureReal_mono hSub).trans ?_
    have hPos : 0<(R n)^8 := pow_pos (hR n) 8
    refine le_of_mul_le_mul_left ?_ hPos
    have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all (ρ n) hE₀) hE ((R n)^8)
    refine (hM.trans hMean).trans_eq ?_
    change D*(l n+1:ℝ)/(s n)^8=(R n)^8*(D*((l n+1:ℝ)/W n)*(W n)⁻¹)
    have hS : (s n)^8=(W n)^4 := by rw [show (8:ℕ)=2*4 by decide,pow_mul,hs₂]
    have hA : (a n)^8=(W n)^2 := by
      calc
        _ = (((a n)^2)^2)^2 := by ring
        _ = _ := by rw [ha₂,hs₂]
    rw [hS]
    simp only [R,inv_pow,hA]
    field_simp [(hW n).ne']
  · filter_upwards [hl.eventually_ge_atTop 1,hRatio.eventually_le_const (show τ<τ+1 by linarith)]
      with n hn hBound
    obtain ⟨hI,hM⟩ := H₂ (l n) hn (hW n)
    refine ⟨hI,hM.trans ?_⟩
    change _/(s n)^2≤_
    rw [hs₂,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hBound hB


theorem exists_integrable_and_integral_crossoverBulkClosedFrameSize_le
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (k p : ℕ) (hp : 0<p) :
    ∃ B : ℝ,0≤B ∧ ∀ (l : ℕ),1≤l → ∀ {q W : ℝ},0≤q → q≤1-δ → 0<W →
      ∀ hK : (ginibreCyclicComplexRowCovariance l q W).PosDef,
      let μ := ginibreFrameHierarchicalLaw l q W hK (k+1)
      let H (x : Fin l→X[k]) := ∑ i,(ginibreFrameCoordinateSize (ginibreFrameCloseCoordinates x i))^p
      Integrable H μ ∧ (∫ x,H x ∂μ)≤B*(l+1:ℝ)/(Real.sqrt W)^p := by
  obtain ⟨B,hB,hP⟩ := exists_integral_crossoverBulkClosedFrameSize_power_le hδ hδ₁ k p hp
  refine ⟨B,hB,?_⟩
  intro l hl q W hq hBulk hW hK μ H
  let ρ := crossoverHierarchicalFrameCoupling l q W (k+1)
  have hF : Measurable H := by
    apply Finset.measurable_sum
    intro i _
    let s (x : Fin l→X[k]) : Pair[l,k] := (x,0)
    have hs : Measurable s := measurable_id.prodMk measurable_const
    exact (((measurable_crossoverCenterClosedFrameSize k l i).comp hs).pow_const p)
  have hMap : ρ.map Prod.fst=μ := map_fst_crossoverHierarchicalFrameCoupling l q W hK (k+1)
  obtain ⟨hI,hM⟩ := hP l hl hq hBulk hW
  rw [← hMap,integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]
  exact ⟨(integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).mpr hI,hM⟩

end NHBandPoisson
