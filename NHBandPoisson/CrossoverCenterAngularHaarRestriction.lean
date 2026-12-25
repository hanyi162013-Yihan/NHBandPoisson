module

public import NHBandPoisson.CrossoverCenterCompactChartAgreement
public import NHBandPoisson.CrossoverSpatialAngularAbsoluteTransport
public import NHBandPoisson.CrossoverCenterAngularCompactLikelihood
public import NHBandPoisson.GinibrePhysicalAngularCutoff

/-! Exact Haar transport on the same hard angular chart used by the
joint winding and physical determinant limits. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "Ω[" k "," l "]" => (J[l]→G[k])

def crossoverCenterPhysicalAngularChart (k l : ℕ) (R b : ℝ) : Set Ω[k,l] :=
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight 0
  let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
  let E := @ginibreProductExponential (k+1) J[l] _
  let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l]) R
  E '' {v ∈ S | ∀ i, ginibreAngularStepEnergy (E (T v) i)<b}

theorem exists_crossoverCenterPhysicalAngularChart_contains_small_steps (k : ℕ)
    {R b : ℝ} (hR : 0<R) (hb : 0<b) :
    ∃ q>0, ∀ l : ℕ,
      {y : Ω[k,l] | ∀ i, ginibreAngularStepEnergy (y i)<q} ⊆
        crossoverCenterPhysicalAngularChart k l R b := by
  obtain ⟨q,hq,H⟩ := exists_ginibrePhysicalAngularCutoff_eq_one (k+1) (Nat.succ_pos k)
    (qMax:=0) le_rfl zero_lt_one hR hb
  refine ⟨q,hq,fun l y hy ↦ ?_⟩
  obtain ⟨v,hv,rfl,hCut⟩ := H l 0 ⟨le_rfl,le_rfl⟩ y hy
  refine ⟨v,⟨hv,fun i ↦ ?_⟩,rfl⟩
  by_contra hi
  rw [ginibreAngularHeatCutoff_eq_zero hb _ i (le_of_not_gt hi)] at hCut
  exact zero_ne_one hCut

theorem exists_crossoverCenterPhysicalAngularChart_subset_small_steps (k : ℕ) {q : ℝ} (hq : 0<q) :
    ∃ R₀>0, ∀ (l : ℕ) (R b : ℝ), R≤R₀ →
      crossoverCenterPhysicalAngularChart k l R b ⊆
        {y : Ω[k,l] | ∀ i, ginibreAngularStepEnergy (y i)<q} := by
  obtain ⟨R₀,hR₀,H⟩ := exists_ginibreProductExponential_cyclicTransfer_stepEnergy_lt
    (k+1) (Nat.succ_pos k) hq
  refine ⟨R₀,hR₀,fun l R b hR y hy ↦ ?_⟩
  obtain ⟨v,⟨hv,_⟩,hvy⟩ := hy
  rw [← hvy]
  exact H hR v hv

set_option maxHeartbeats 12000000 in
theorem CrossoverCenterAngularChart.exists_hardCutoffHaarTransport
    {k : ℕ} {l W : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {RMax : ℝ} (hMax : 0<RMax) :
    ∃ R b₀ : ℝ, 0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤δ ∧
    ∀ b, 0<b → b≤b₀ →
    ∀ᶠ n in atTop,
      let t := 3/(2*(W n:ℝ))
      let E := @ginibreProductExponential (k+1) J[l n] _
      let A := crossoverCenterPhysicalAngularChart k (l n) R b
      let D := crossoverCompactCyclicLinearJacobian (k+1) (l n) 0 *
        (ginibreHeatGaussianPrefactor (k+1) t)^(l n+1)
      let μ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      MeasurableSet A ∧ (∀ᵐ u ∂ν, E (Z n u)∈A) ∧
        μ.withDensity (A.indicator (fun y ↦ ENNReal.ofReal
          (∏ i, ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^(W n-(k+1))))) =
          (ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹) •
            ν.map (E ∘ Z n) := by
  classical
  have hk : 0<k+1 := Nat.succ_pos k
  have hq : (0:ℝ)∈Icc 0 0 := ⟨le_rfl,le_rfl⟩
  obtain ⟨rG,hrG,hCover⟩ := exists_ginibreCyclicHeatChartCover (k+1) hk (qMax:=0) le_rfl zero_lt_one
  obtain ⟨rC,hrC,hCont⟩ := exists_continuousOn_ginibreCyclicHaarJacobian (k+1) hk (qMax:=0) le_rfl zero_lt_one
  obtain ⟨_,rJ,_,hrJ,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k+1) hk (qMax:=0) le_rfl zero_lt_one
  obtain ⟨t₀,s,_,ht₀,hs,_,hHeat⟩ := exists_ginibreHeatMatrixLog_relative (k+1)
  let S₀ := Real.sqrt s/((k:ℝ)+2)
  have hS₀ : 0<S₀ := div_pos (Real.sqrt_pos.mpr hs) (by positivity)
  obtain ⟨R,hR,hRmax,hTransport⟩ := exists_crossoverSpatialAngularAbsoluteTransport k
    (lt_min hMax (lt_min hrG (lt_min hrC hrJ)))
  have hRgeom := hRmax.trans (min_le_right _ _)
  have hRG : R≤rG := hRgeom.trans (min_le_left _ _)
  have hRC : R≤rC := hRgeom.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRJ : R≤rJ := hRgeom.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e,ζ₀,Z₀,he,heδ,hζ₀,hZ₀,hHerm,hLog,hAgree,hSize,hTr,hTransfer⟩ :=
    h.exists_small_extension hδ hζ hZ (half_pos hR) hS₀
  refine ⟨R,e/2,hR,hRmax.trans (min_le_left _ _),half_pos he,(half_lt_self he).le.trans heδ,?_⟩
  intro b hb hbe
  have htb : Tendsto (fun n ↦ 3/(2*(W n:ℝ))) atTop (𝓝 0) := by
    have h₁ := ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hWidth)).const_mul (3/2:ℝ))
    have h₂ : Tendsto (fun n ↦ (3/2:ℝ)*(W n:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero] using h₁
    refine h₂.congr fun n ↦ ?_
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,mul_assoc,mul_comm ((2:ℝ)⁻¹)]
  filter_upwards [hWidth.eventually_ge_atTop (k+1),htb.eventually_le_const ht₀] with n hn htn
  intro t E A D μ ν
  let p := (finRotate (l n+1)).symm
  let a := ginibreAngularIncrementWeight 0
  let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
  let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l n]) R
  have ht : 0<t := by unfold t; positivity [hW n]
  let B (r : ℝ) : Set Ω[k,l n] := {u | ∀ i, ginibreAngularStepEnergy (u i)<r}
  have hB (r : ℝ) : MeasurableSet (B r) := by
    rw [show B r=⋂ i : J[l n],{u : Ω[k,l n] | ginibreAngularStepEnergy (u i)<r} by ext; simp [B]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
  let c := ginibreAngularHeatCutoff (k:=k+1) (I:=J[l n]) e
  have hSmall {u : Ω[k,l n]} (hu : u∈B b) : u∈B e :=
    fun i ↦ (hu i).trans_le (hbe.trans (half_lt_self he).le)
  have hCutOne {u : Ω[k,l n]} (hu : u∈B b) : c u=1 :=
    ginibreAngularHeatCutoff_eq_one he u (fun i ↦ (hu i).le.trans hbe)
  have hCutZero {u : Ω[k,l n]} (hu : u∉B e) : c u=0 := by
    obtain ⟨i,hi⟩ := not_forall.mp hu
    exact ginibreAngularHeatCutoff_eq_zero he u i (le_of_not_gt hi)
  have hHS (u : G[k]) : ginibreHilbertSchmidtSq (ζ₀ u)<s := by
    have hd : (k+1:ℝ)*S₀<Real.sqrt s := by
      unfold S₀
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.sqrt_pos.mpr hs])
    calc
      _ ≤ (k+1:ℝ)^2*‖ζ₀ u‖^2 := by simpa only [Nat.cast_succ] using ginibreHilbertSchmidtSq_le_operator (ζ₀ u)
      _ ≤ ((k+1:ℝ)*S₀)^2 := by rw [mul_pow]; gcongr; exact (hHerm u).2
      _ < (Real.sqrt s)^2 := pow_lt_pow_left₀ hd (by positivity) (by decide)
      _ = s := Real.sq_sqrt hs.le
  have hPos (u : Ω[k,l n]) (hu : c u≠0) :
      0<crossoverCompactCyclicHaarJacobian 0 (Z₀ n u) ∧
        ∀ i,0<ginibreUnitaryHeatReal (k+1) t (u i) := by
    have heu : u∈B e := by by_contra h'; exact hu (hCutZero h')
    obtain ⟨v,_,hv⟩ := hJac (l n) 0 hq (Z₀ n u)
      (fun i ↦ (hSize n u i).trans ((half_lt_self hR).le.trans hRJ))
    refine ⟨?_,fun i ↦ ?_⟩
    change crossoverCompactCyclicHaarJacobian 0 (Z₀ n u)=_ at hv
    rw [hv]
    exact mul_pos (ginibreCyclicAngularLinearJacobian_pos (k+1) (l n) le_rfl zero_lt_one) (Real.exp_pos _)
    exact (div_pos_iff_of_pos_right
      (mul_pos (ginibreHeatGaussianPrefactor_pos (k+1) t ht) (Real.exp_pos _))).mp
      (hHeat t ht htn (ζ₀ (u i)) (hHerm _).1 (hHS _) (u i) (hLog _ (heu i)).2.symm).1
  obtain ⟨f,hf,hfSupport,hfOn,hMap⟩ := hTransport (l n) (W n) hn ht ζ₀ (Z₀ n) hζ₀ (hZ₀ n)
    (fun u ↦ (hHerm u).1) (fun u hu ↦ (hLog u hu).2) (hSize n) (hTr n) (hTransfer n)
    c (continuous_ginibreAngularHeatCutoff _) (fun u ↦ (ginibreAngularHeatCutoff_mem_Icc e u).1)
    (fun u ⟨i,hi⟩ ↦ ginibreAngularHeatCutoff_eq_zero he u i hi) hPos
  obtain ⟨hS,hInj,_,hCover⟩ := hCover (l n) 0 hq R hR hRG
  let ξ (u : Ω[k,l n]) := ginibreCyclicCoordinateMatrix (Z₀ n u)
  obtain ⟨hXS,hRound,_,_⟩ := hCover e ζ₀ (fun u ↦ (hHerm u).1) (fun u hu ↦ (hLog u hu).2) ξ
    (fun u i ↦ ⟨isHermitian_ginibreCyclicCoordinateMatrix _ _,hSize n u i⟩) (hTransfer n)
  simp only [ξ,ginibreCyclicCoordinateEncode_matrix] at hXS hRound
  let ES (v : S) : Ω[k,l n] := E v
  let TS (v : S) : Ω[k,l n] := E (T v)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hE : Continuous E := continuous_ginibreProductExponential
  have hES : Continuous ES := hE.comp continuous_subtype_val
  have hEmb : MeasurableEmbedding ES := (hES.isClosedEmbedding (fun _ _ h' ↦
    Subtype.ext (hInj (Subtype.property _) (Subtype.property _) h'))).measurableEmbedding
  have hTS : Continuous TS := hE.comp (continuousOn_iff_continuous_domRestrict.mp
    ((hCont (l n) 0 hq).1.mono (fun _ hv i ↦ (hv i).trans hRC)))
  have hA : MeasurableSet A := by
    rw [show A=ES '' (TS ⁻¹' B b) by
      ext y
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        exact ⟨⟨x,hx⟩,hx',rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,⟨x.property,hx⟩,rfl⟩]
    exact hEmb.measurableSet_image.mpr ((hB b).preimage hTS.measurable)
  let q := ginibreAngularAbsoluteLikelihood c (fun u ↦
    crossoverCompactChartLogAmplitude t (W n) 0 (Z₀ n u) (ζ₀ ∘ u) u)
  let ν₀ := ginibreSpectralHeatBridge (k+1) t (l n)
  let C := ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t) 1 * ENNReal.ofReal D⁻¹
  have hLeft : (μ.withDensity (fun u ↦ ENNReal.ofReal (f u))).restrict A =
      μ.withDensity (A.indicator (fun y ↦ ENNReal.ofReal
        (∏ i, ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^(W n-(k+1))))) := by
    rw [restrict_withDensity hA,← withDensity_indicator hA]
    congr 1
    funext y
    by_cases hy : y∈A
    · obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hy
      have hy' : E x∈A := ⟨x,⟨hx,hx'⟩,rfl⟩
      rw [indicator_of_mem hy',indicator_of_mem hy',hfOn x hx,hCutOne hx',one_mul]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy]
  have hM : Measurable (E ∘ Z₀ n) := hE.measurable.comp (hZ₀ n)
  have hpre (u : Ω[k,l n]) (hu : u∈B e) : (E ∘ Z₀ n) u∈A ↔ u∈B b := by
    have hR' : E (T (Z₀ n u))=u := hRound u hu
    constructor
    · rintro ⟨v,⟨hv,hv'⟩,hEq⟩
      have hEq' : v=Z₀ n u := hInj hv (hXS u) hEq
      change E (T v)∈B b at hv'
      rwa [hEq',hR'] at hv'
    · intro hu'
      refine ⟨Z₀ n u,⟨hXS u,?_⟩,rfl⟩
      change E (T (Z₀ n u))∈B b
      rwa [hR']
  have htW : 3/(2*t)=(W n:ℝ) := by unfold t; field_simp
  have hDensity :
      ((E ∘ Z₀ n) ⁻¹' A).indicator q = fun u ↦
        ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u) := by
    funext u
    by_cases hub : u∈B b
    · have hue := hSmall hub
      have hLogEq : ζ₀ ∘ u=ζ ∘ u := funext fun i ↦ (hLog _ (hue i)).1
      have hmem : u∈(E ∘ Z₀ n) ⁻¹' A := (hpre u hue).mpr hub
      rw [indicator_of_mem hmem]
      unfold q ginibreAngularAbsoluteLikelihood crossoverCenterAngularCompactLikelihood
      rw [indicator_of_mem hub,hCutOne hub,one_mul]
      dsimp only
      rw [hAgree n u hue,hLogEq,htW]
    · unfold crossoverCenterAngularCompactLikelihood
      rw [indicator_of_notMem hub,ENNReal.ofReal_zero]
      by_cases hue : u∈B e
      · have hnot : u∉(E ∘ Z₀ n) ⁻¹' A := fun hy ↦ hub ((hpre u hue).mp hy)
        rw [indicator_of_notMem hnot]
      · have hZero : q u=0 := by
          unfold q ginibreAngularAbsoluteLikelihood
          rw [hCutZero hue,zero_mul,ENNReal.ofReal_zero]
        by_cases hmem : u∈(E ∘ Z₀ n) ⁻¹' A
        · rw [indicator_of_mem hmem,hZero]
        · rw [indicator_of_notMem hmem]
  have hOff : ν (B b)ᶜ=0 := by
    unfold ν
    rw [withDensity_apply _ (hB b).compl]
    exact setLIntegral_eq_zero (hB b).compl (fun u hu ↦ by
      unfold crossoverCenterAngularCompactLikelihood
      rw [indicator_of_notMem (show u∉B b from hu),ENNReal.ofReal_zero]
      rfl)
  have hGood : ∀ᵐ u ∂ν,u∈B b := ae_iff.mpr hOff
  have hAE : E ∘ Z₀ n =ᵐ[ν] E ∘ Z n :=
    hGood.mono fun u hu ↦ congrArg E (hAgree n u (hSmall hu))
  refine ⟨hA,hGood.mono (fun u hu ↦ ?_),?_⟩
  · rw [← hAgree n u (hSmall hu)]
    exact (hpre u (hSmall hu)).mpr hu
  · rw [← hLeft,hMap,Measure.restrict_smul,Measure.restrict_map hM hA,
      restrict_withDensity (hA.preimage hM),← withDensity_indicator (hA.preimage hM),hDensity]
    exact congrArg (fun ν₁ ↦ C • ν₁) (Measure.map_congr hAE)

end NHBandPoisson
