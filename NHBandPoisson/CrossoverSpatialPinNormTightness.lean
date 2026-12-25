module

public import NHBandPoisson.CrossoverSpatialPinNormRegularSections
public import NHBandPoisson.CrossoverSpatialCriticalRegularHeightTail
public import NHBandPoisson.CrossoverSpatialCriticalAllDefectLimit
public import NHBandPoisson.CrossoverSpatialAngularRegularHaar

/-! Tightness of the absolute centered pin in height, strict entries,
and combined tangent and angular energy. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Y[" k "," l "]" => (J[l]→G[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Y[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "Ω[" k "," l "]" => X[k,l]×(I[k]×C[k,l])

theorem measurable_crossoverSpatialMicroscopicEnergy (k l : ℕ) (eA eP : ℝ) :
    Measurable (fun p : X[k,l]×Y[k,l] ↦ crossoverSpatialMicroscopicEnergy k l eA eP p.1 p.2) := by
  let f (Y : Y[k,l]) := ∑ i,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)
  have hf : Measurable f := Finset.measurable_sum _ (fun i _ ↦
    measurable_ginibreAngularStepEnergy.comp ((measurable_pi_apply i).comp measurable_ginibreCyclicHeightIncrements))
  unfold crossoverSpatialMicroscopicEnergy
  simp_rw [sum_ginibreRingAngularGap_eq_twice_totalStepEnergy,ginibreTotalStepEnergy]
  exact ((measurable_ginibreFrameFieldEnergy.comp
    (measurable_ginibreFrameClosedTangentField.comp measurable_fst)).const_mul eP).add
    (((hf.comp measurable_snd).const_mul 2).const_mul eA)

private def crossoverSpatialEnergyCoordinates (k l : ℕ) :
    Ω[k,l] → X[k,l]×Y[k,l] := fun p ↦ (p.1,p.2.2.2)

private theorem measurable_crossoverSpatialEnergyCoordinates (k l : ℕ) :
    Measurable (crossoverSpatialEnergyCoordinates k l) := by
  have hf : Measurable (Prod.fst : Ω[k,l] → X[k,l]) := measurable_fst
  have hg : Measurable (Prod.snd : Ω[k,l] → I[k]×C[k,l]) := measurable_snd
  have hh : Measurable (Prod.snd : I[k]×C[k,l] → C[k,l]) := measurable_snd
  have hi : Measurable (Prod.snd : C[k,l] → Y[k,l]) := measurable_snd
  exact hf.prodMk (hi.comp (hh.comp hg))

theorem measurableSet_crossoverSpatialMicroscopicEnergyAbove
    (k l : ℕ) (eA eP b : ℝ) :
    MeasurableSet {p : Ω[k,l] | b≤crossoverSpatialMicroscopicEnergy k l eA eP p.1 p.2.2.2} := by
  let g : X[k,l]×Y[k,l] → ℝ := fun z ↦ crossoverSpatialMicroscopicEnergy k l eA eP z.1 z.2
  change MeasurableSet ((g ∘ crossoverSpatialEnergyCoordinates k l) ⁻¹' Set.Ici b)
  have hg : Measurable g := measurable_crossoverSpatialMicroscopicEnergy k l eA eP
  exact (hg.comp (measurable_crossoverSpatialEnergyCoordinates k l)) measurableSet_Ici

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem crossoverSpatialPinNormMeasure_apply_energyTail (k l W : ℕ) (hW : 0<W)
    (ξ : F[k]→ℂ) (a : J[l]→ℂ) (S : Set X[k,l]) (hS : MeasurableSet S) (r q eA eP b : ℝ) :
    let ε := (Real.sqrt ((l+1:ℝ)*W))⁻¹
    let z (i : F[k]) := (ε:ℂ)*ξ i
    let C₀ := crossoverSpatialRegularRadialAngularDomain k l r q
    crossoverSpatialPinNormMeasure k l W ξ a {p : Ω[k,l] | p.1∈S ∧ p.2.2∈C₀ ∧
      b≤crossoverSpatialMicroscopicEnergy k l eA eP p.1 p.2.2.2} =
      ∫⁻ x in S,crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x
        (crossoverSpatialPhysicalComplement x) z a ε r q 0 eA eP b
        ∂ginibreFrameNormalizedTrueTangentMeasure k l W 0 := by
  intro ε z C₀
  let B (x : X[k,l]) := C₀∩{p : C[k,l] | b≤crossoverSpatialMicroscopicEnergy k l eA eP x p.2}
  have hC := measurableSet_crossoverSpatialRegularRadialAngularDomain k l r q
  have hE := measurableSet_crossoverSpatialMicroscopicEnergyAbove k l eA eP b
  have hB : MeasurableSet {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈B p.1} := by
    rw [show {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈B p.1} =
      (S×ˢ((univ : Set I[k])×ˢC₀))∩{p : Ω[k,l] |
        b≤crossoverSpatialMicroscopicEnergy k l eA eP p.1 p.2.2.2} by
      ext p
      simp only [B,mem_prod,mem_inter_iff,mem_ofPred_eq,and_assoc]]
    exact (hS.prod (MeasurableSet.univ.prod hC)).inter hE
  have hEq : {p : Ω[k,l] | p.1∈S ∧ p.2.2∈C₀ ∧
      b≤crossoverSpatialMicroscopicEnergy k l eA eP p.1 p.2.2.2} =
      {p : Ω[k,l] | p.1∈S ∧ p.2.1∈(univ : Set I[k]) ∧ p.2.2∈B p.1} := by
    ext p
    simp only [B,mem_univ,true_and,mem_ofPred_eq,mem_inter_iff]
  rw [hEq,crossoverSpatialPinNormMeasure_apply_sections k l W ξ a S (fun _ ↦ univ) B hS hB]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro x
  have h := (crossoverSpatialPhysicalRegularStrictMass_on_energyTail_eq_microscopic k l W hW x
    (crossoverSpatialPhysicalComplement x) ξ a r q eA eP b).symm
  unfold crossoverSpatialPinCoordinateWeight
  exact h

theorem crossoverSpatialPhysicalRegularStrictMass_on_energyTail_mono (k l W : ℕ)
    (x : X[k,l]) (U : Matrix (J[l]×F[k]) (Fin ((k+1)*l)) ℂ)
    (z : F[k]→ℂ) (a : J[l]→ℂ) (ε : ℝ) {r₁ r₂ q₁ q₂ : ℝ}
    (hr : r₁≤r₂) (hq : q₁≤q₂) (s eA eP b : ℝ) :
    crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x U z a ε r₁ q₁ s eA eP b ≤
      crossoverSpatialPhysicalRegularStrictMass_on_energyTail k l W x U z a ε r₂ q₂ s eA eP b := by
  unfold crossoverSpatialPhysicalRegularStrictMass_on_energyTail
  exact mul_le_mul' le_rfl (lintegral_mono fun t ↦ mul_le_mul' le_rfl
    (crossoverSpatialPhysicalJointRegularMass_mono _ _ hr hq))

set_option maxHeartbeats 14000000 in
theorem exists_eventually_crossoverSpatialPinNormMeasure_tight_height_strict_energy
    (k : ℕ) {D₀ τ : ℝ} (hD₀ : 0≤D₀) (hτ : 0<τ)
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    (hWpos : ∀ n,0<W n)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ))
    (ξ : ℕ→F[k]→ℂ) (hSrc : ∀ᶠ n in atTop,ginibreHilbertSchmidtSq (diagonal (ξ n))≤D₀)
    {p : ℝ} (hp : 0<p) :
    ∃ H K E : ℝ, 0<H ∧ 0<K ∧ 0<E ∧
    ∀ᶠ n in atTop, crossoverSpatialPinNormMeasure k (l n) (W n) (ξ n) 0
      {v : Ω[k,l n] | (∃ i,H<max ‖ginibreFrameAnchoredPrefix v.1 i‖
          ‖(ginibreFrameAnchoredPrefix v.1 i)⁻¹‖) ∨
        v.2.1∉Metric.closedBall 0 K ∨ E≤crossoverSpatialMicroscopicEnergy k (l n) 1 1 v.1 v.2.2.2}
      ≤ ENNReal.ofReal p := by
  let d := p/4
  have hd : 0<d := by positivity
  have hdE : 0<ENNReal.ofReal d := ENNReal.ofReal_pos.mpr hd
  obtain ⟨β₀,r₀,q₀,hβ₀,hr₀,hq₀,C,hC,HS⟩ := exists_eventually_crossoverSpatialCriticalRegularStrictTail_le
    k (A₀:=0) hD₀ hτ l W hl hW hWpos hRatio
  obtain ⟨β₁,r₁,q₁,hβ₁,hr₁,hq₁,HH⟩ := exists_eventually_crossoverSpatialCriticalRegularHeightTail_le
    k (A₀:=0) hD₀ hτ l W hl hW hWpos hRatio
  obtain ⟨β₂,r₂,q₂,hβ₂,hr₂,hq₂,C₂,hC₂,HE⟩ :=
    exists_eventually_crossoverSpatialCriticalRegularEnergyTail_le k (A₀:=0) (eA:=1) (eP:=1)
      zero_le_one zero_le_one hD₀ hτ l W hl hW hWpos hRatio
  obtain ⟨H,hH,HH⟩ := HH d hd
  let β := min β₀ (min β₁ β₂)
  let rMax := min r₀ (min r₁ r₂)
  let qMax := min q₀ (min q₁ q₂)
  obtain ⟨s₀,r,q,hs₀,hr,hq,hrMax,hqMax,hClip,HD⟩ :=
    exists_tendsto_crossoverSpatialAllDefectMass_below_cutoffs k (A₀:=0) hD₀ hτ
      (lt_min hβ₀ (lt_min hβ₁ hβ₂)) (lt_min hr₀ (lt_min hr₁ hr₂)) (lt_min hq₀ (lt_min hq₁ hq₂))
      l W hl hW hWpos hRatio
  let Q n := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
  let a (n : ℕ) : J[l n]→ℂ := 0
  let ε n := (Real.sqrt ((l n+1:ℝ)*W n))⁻¹
  let z (n : ℕ) (i : F[k]) := (ε n:ℂ)*ξ n i
  let U (n : ℕ) (x : X[k,l n]) := crossoverSpatialPhysicalComplement x
  have hScale : ∀ᶠ n in atTop, diagonal (z n)=(ε n:ℂ) • diagonal (ξ n) ∧
    (W n:ℝ)*(l n+1:ℝ)*(ε n)^2=1 ∧ (∀ i,‖a n i‖≤0) ∧
    (∀ i,ginibreHilbertSchmidtSq (diagonal (ξ n)-a n i • (1:M[k]))≤D₀) := by
    filter_upwards [hSrc] with n hn
    refine ⟨?_,?_,?_⟩
    · ext i j
      by_cases hij : i=j
      · subst j; simp [z,Matrix.smul_apply,smul_eq_mul]
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.smul_apply,smul_eq_mul]
    · have hWide : 0<(l n+1:ℝ)*W n := mul_pos (by positivity) (Nat.cast_pos.mpr (hWpos n))
      unfold ε
      rw [inv_pow,Real.sq_sqrt hWide.le,mul_comm (W n:ℝ),mul_inv_cancel₀ hWide.ne']
    · simpa only [a,Pi.zero_apply,norm_zero,le_refl,zero_smul,sub_zero,forall_const,true_and] using hn
  have hU : ∀ᶠ n in atTop,∀ x : X[k,l n],
      let V := ginibreRingFrameNormalScale (l n) • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      (U n x)ᴴ*(U n x)=1 ∧ U n x*(U n x)ᴴ+V*Vᴴ=1 :=
    .of_forall fun n x ↦ crossoverSpatialPhysicalComplement_grams x
  have hOne (α : ℝ) : ∀ᶠ n in atTop, (∫⁻ x in (ginibreFrameClippingBox α : Set X[k,l n]),
        (1:ℝ≥0∞)^2 ∂Q n) ≤ 1 := .of_forall fun n ↦ by
    rw [one_pow,lintegral_one,Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _)
  have hD := HD z (fun n ↦ diagonal (ξ n)) a ε hScale U hU
  have hHlim := HH z (fun n ↦ diagonal (ξ n)) a ε hScale U (hU.mono fun _ h x _ ↦ h x)
  have hSlim := HS z (fun n ↦ diagonal (ξ n)) a ε hScale U (hU.mono fun _ h x _ ↦ h x)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) ENNReal.one_ne_top (hOne β₀)
  have hElim := HE z (fun n ↦ diagonal (ξ n)) a ε hScale U (hU.mono fun _ h x _ ↦ h x)
    (fun _ _ ↦ 1) (fun _ ↦ measurable_const) ENNReal.one_ne_top (hOne β₂)
  have hDecay (C' : ℝ≥0∞) (hC' : C'≠⊤) :
      Tendsto (fun s : ℝ ↦ C'*ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
    have h₀ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [Function.comp_def,ENNReal.ofReal_zero,mul_zero] using ENNReal.Tendsto.const_mul h₀ (Or.inr hC')
  obtain ⟨s,hs,hsB⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((hDecay C hC).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<5))).eventually_le_const hdE)).exists
  obtain ⟨E,hE,hEB⟩ := ((eventually_gt_atTop (0:ℝ)).and ((hDecay C₂ hC₂).eventually_le_const hdE)).exists
  let K := Real.sqrt (k+1:ℝ)*H^2*Real.sqrt s
  have hK : 0<K := by unfold K; positivity
  have hKs : (K/(Real.sqrt (k+1:ℝ)*H^2))^2=s := by
    unfold K
    rw [mul_div_cancel_left₀ _ (by positivity : Real.sqrt (k+1:ℝ)*H^2≠0),Real.sq_sqrt hs.le]
  refine ⟨H,K,E,hH,hK,hE,?_⟩
  filter_upwards [hD.eventually_le_const hdE,hHlim,hSlim,hElim] with n hDn hHn hSn hEn
  let ν := crossoverSpatialPinNormMeasure k (l n) (W n) (ξ n) 0
  let P := crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) s₀
  let C₀ := crossoverSpatialRegularRadialAngularDomain k (l n) r q
  let Bad := {x : X[k,l n] | ∃ i,H<max ‖ginibreFrameAnchoredPrefix x i‖
          ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖}
  let V := (Metric.closedBall (0 : I[k]) K)ᶜ
  let D₁ := P×ˢ((univ : Set I[k])×ˢ(univ : Set C[k,l n]))
  let D₂ := Pᶜ×ˢ((univ : Set I[k])×ˢC₀ᶜ)
  let B₁ := (Pᶜ∩Bad)×ˢ((univ : Set I[k])×ˢC₀)
  let B₂ := (Pᶜ∩Badᶜ)×ˢ(V×ˢC₀)
  let B₃ := {v : Ω[k,l n] | v.1∈Pᶜ ∧ v.2.2∈C₀ ∧
    E≤crossoverSpatialMicroscopicEnergy k (l n) 1 1 v.1 v.2.2.2}
  have hP := measurableSet_crossoverSpatialPositiveDefectDomain (k:=k) (l:=l n) s₀
  have hC₀ := measurableSet_crossoverSpatialRegularRadialAngularDomain k (l n) r q
  have hBad := measurableSet_crossoverSpatialAnchoredHeightBad k (l n) H
  have hxClip (x : X[k,l n]) (hx : x∈Pᶜ) : x∈ginibreFrameClippingBox β :=
    hClip x (not_not.mp hx)
  have hClip₀ : Pᶜ⊆(ginibreFrameClippingBox β₀ : Set X[k,l n]) :=
    fun x hx i j ↦ (hxClip x hx i j).trans (min_le_left _ _)
  have hClip₁ : Pᶜ⊆(ginibreFrameClippingBox β₁ : Set X[k,l n]) :=
    fun x hx i j ↦ (hxClip x hx i j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hClip₂ : Pᶜ⊆(ginibreFrameClippingBox β₂ : Set X[k,l n]) :=
    fun x hx i j ↦ (hxClip x hx i j).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDef : ν D₁+ν D₂ ≤ ENNReal.ofReal d := by
    unfold D₁ D₂ ν
    rw [crossoverSpatialPinNormMeasure_apply_radialAngular _ _ _ (hWpos n) _ _ _ _ hP MeasurableSet.univ,
      crossoverSpatialPinNormMeasure_apply_radialAngular _ _ _ (hWpos n) _ _ _ _ hP.compl hC₀.compl]
    simp_rw [crossoverSpatialPhysicalStrictPinMassOn_univ,crossoverSpatialPhysicalStrictPinMassOn_defect]
    exact hDn
  have hHeight : ν B₁≤ENNReal.ofReal d := by
    unfold B₁ ν C₀
    rw [crossoverSpatialPinNormMeasure_apply_regular _ _ _ (hWpos n) _ _ _ (hP.compl.inter hBad)]
    have hSub : Pᶜ∩Bad ⊆ (ginibreFrameClippingBox β₁ : Set X[k,l n])∩Bad :=
      fun x hx ↦ ⟨hClip₁ hx.1,hx.2⟩
    refine ((lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularStrictMass_mono x (U n x)
      (z n) (a n) (ε n) (hrMax.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hqMax.trans ((min_le_right _ _).trans (min_le_left _ _))) le_rfl).trans
      (lintegral_mono_set hSub)).trans (hHn 0 le_rfl)
  have hStrict : ν B₂≤ENNReal.ofReal d := by
    have hFH (x : X[k,l n]) (hx : x∈Pᶜ∩Badᶜ) (i : J[l n]) :
        max ‖ginibreFrameAnchoredPrefix x i‖ ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H :=
      le_of_not_gt fun hi ↦ hx.2 ⟨i,hi⟩
    refine (crossoverSpatialPinNormMeasure_regular_strict_tail_le _ _ _ (hWpos n) _ _ _
      (hP.compl.inter hBad.compl) r q hH hK.le hFH).trans ?_
    rw [hKs]
    refine ((lintegral_mono fun x ↦ crossoverSpatialPhysicalRegularStrictMass_mono x (U n x)
      (z n) (a n) (ε n) (hrMax.trans (min_le_left _ _)) (hqMax.trans (min_le_left _ _)) le_rfl).trans
      (lintegral_mono_set fun x hx ↦ hClip₀ hx.1)).trans ?_
    have h := hSn s
    simp only [one_mul,ENNReal.one_rpow,mul_one] at h
    exact h.trans (by simpa only [Function.comp_apply,id_eq,neg_div] using hsB)
  have hEnergy : ν B₃≤ENNReal.ofReal d := by
    unfold B₃ ν C₀
    rw [crossoverSpatialPinNormMeasure_apply_energyTail _ _ _ (hWpos n) _ _ _ hP.compl]
    let f₂ (x : X[k,l n]) := crossoverSpatialPhysicalRegularStrictMass_on_energyTail k (l n) (W n)
      x (U n x) (z n) (a n) (ε n) r₂ q₂ 0 1 1 E
    calc
      _ ≤ ∫⁻ x in Pᶜ,f₂ x ∂Q n := lintegral_mono fun x ↦
        crossoverSpatialPhysicalRegularStrictMass_on_energyTail_mono k (l n) (W n) x
          (U n x) (z n) (a n) (ε n) (hrMax.trans ((min_le_right _ _).trans (min_le_right _ _)))
          (hqMax.trans ((min_le_right _ _).trans (min_le_right _ _))) 0 1 1 E
      _ ≤ ∫⁻ x in ginibreFrameClippingBox β₂,f₂ x ∂Q n := lintegral_mono_set hClip₂
      _ ≤ _ := by
        have hv := hEn 0 E
        simp only [one_mul,ENNReal.one_rpow,mul_one,neg_zero,zero_div,zero_sub] at hv
        exact hv.trans hEB
  have hSub : {v : Ω[k,l n] | v.1∈Bad ∨ v.2.1∈V ∨
      E≤crossoverSpatialMicroscopicEnergy k (l n) 1 1 v.1 v.2.2.2} ⊆ ((D₁∪D₂)∪B₁)∪(B₂∪B₃) := by
    intro v hv
    by_cases hP' : v.1∈P
    · exact Or.inl (Or.inl (Or.inl ⟨hP',mem_univ _,mem_univ _⟩))
    · by_cases hC' : v.2.2∈C₀
      · by_cases hB' : v.1∈Bad
        · exact Or.inl (Or.inr ⟨⟨hP',hB'⟩,mem_univ _,hC'⟩)
        · rcases hv with h|h|h
          · exact (hB' h).elim
          · exact Or.inr (Or.inl ⟨⟨hP',hB'⟩,h,hC'⟩)
          · exact Or.inr (Or.inr ⟨hP',hC',h⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hP',mem_univ _,hC'⟩))
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _ |>.trans hDef) hHeight))
    ((measure_union_le _ _).trans (add_le_add hStrict hEnergy))).trans_eq ?_
  simp_rw [← ENNReal.ofReal_add hd.le hd.le]
  rw [← ENNReal.ofReal_add (by positivity : 0≤d+d) (by positivity : 0≤d+d)]
  congr 1
  dsimp only [d]
  ring

end NHBandPoisson
