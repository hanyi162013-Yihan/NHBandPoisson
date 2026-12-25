module

public import NHBandPoisson.CrossoverBulkAngularAbsoluteTransport
public import NHBandPoisson.CrossoverBulkAngularSmallExtension
public import NHBandPoisson.GinibrePhysicalAngularCutoff

/-! Restriction to the exact hard angular chart commutes with the
finite moving-bulk heat change of measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "V[" k "," l "]" => J[l]×(F[k]×F[k])→ℝ
local notation "Ω[" k "," l "]" => J[l]→G[k]

def crossoverBulkPhysicalAngularChart (k l : ℕ) (q R b : ℝ) : Set Ω[k,l] :=
  let p := (finRotate (l+1)).symm
  let a := ginibreAngularIncrementWeight q
  let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
  let E := @ginibreProductExponential (k+1) J[l] _
  let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l]) R
  E '' {v ∈ S | ∀ i,ginibreAngularStepEnergy (E (T v) i)<b}

set_option maxHeartbeats 12000000 in
theorem CrossoverBulkCompactChartData.exists_hardCutoffHaarTransport
    {k : ℕ} {l : ℕ→ℕ} {W t q : ℕ→ℝ} {ε qMax : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverBulkCompactChartData (k+1) l q ε ζ Z) (hδ : 0<ε)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hq : ∀ n,q n∈Icc (0:ℝ) qMax)
    (htPos : ∀ n,0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {RMax : ℝ} (hMax : 0<RMax) :
    ∃ R b₀ : ℝ,0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤ε ∧
    ∀ b>0,b≤b₀ → ∀ᶠ n in atTop,
      let E := @ginibreProductExponential (k+1) J[l n] _
      let A := crossoverBulkPhysicalAngularChart k (l n) (q n) R b
      let D := crossoverCompactCyclicLinearJacobian (k+1) (l n) (q n) *
        (ginibreHeatGaussianPrefactor (k+1) (t n))^(l n+1)
      let μ := ginibreClosedHaarIncrementMeasure (k+1) (l n)
      let ν := (ginibreSpectralHeatBridge (k+1) (t n) (l n)).withDensity
        (fun u ↦ ENNReal.ofReal
          ({y | ∀ i,ginibreAngularStepEnergy (y i)<b}.indicator (fun y ↦ Real.exp
            (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u))
      MeasurableSet A ∧ (∀ᵐ u ∂ν,E (Z n u)∈A) ∧
      (∀ᵐ u ∂ν,Z n u∈ginibreCyclicTransferDomain (k:=k+1) (J:=J[l n]) R) ∧
      ∃ d : Ω[k,l n]→ℝ≥0∞,Measurable d ∧ (∀ y∉A,d y=0) ∧
        (let p := (finRotate (l n+1)).symm
         let a := ginibreAngularIncrementWeight (q n)
         let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
         let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l n]) R
         ∀ v∈S,(∀ i,ginibreAngularStepEnergy (E (T v) i)<b) →
           d (E v)=ENNReal.ofReal (Real.exp
             (ginibreCyclicOrdinaryAngularAction p (W n) (q n) (ginibreCyclicCoordinateMatrix v)).re)) ∧
        μ.withDensity d =
          (ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t n) 1*ENNReal.ofReal D⁻¹) • ν.map (E ∘ Z n) := by
  classical
  have hk : 0<k+1 := Nat.succ_pos k
  obtain ⟨rG,hrG,hCover⟩ := exists_ginibreCyclicHeatChartCover (k+1) hk hq₀ hq₁
  obtain ⟨rC,hrC,hCont⟩ := exists_continuousOn_ginibreCyclicHaarJacobian (k+1) hk hq₀ hq₁
  obtain ⟨_,rJ,_,hrJ,hJac⟩ := exists_ginibreCyclicHaarJacobian_formula (k:=k+1) hk hq₀ hq₁
  obtain ⟨t₀,s,_,htBound,hs,_,hHeat⟩ := exists_ginibreHeatMatrixLog_relative (k+1)
  let S₀ := Real.sqrt s/((k:ℝ)+2)
  have hS₀ : 0<S₀ := div_pos (Real.sqrt_pos.mpr hs) (by positivity)
  obtain ⟨R,hR,hRmax,hTransport⟩ := exists_crossoverBulkAngularAbsoluteTransport (k+1) hk hq₀ hq₁
    (lt_min hMax (lt_min hrG (lt_min hrC hrJ)))
  have hRgeom := hRmax.trans (min_le_right _ _)
  have hRG : R≤rG := hRgeom.trans (min_le_left _ _)
  have hRC : R≤rC := hRgeom.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRJ : R≤rJ := hRgeom.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e,ζ₀,Z₀,he,heδ,hζ₀,hZ₀,hHerm,hLog,hAgree,hSize,hTr,hTransfer,_⟩ :=
    h.exists_small_extension_for_Haar hq₀ hq₁ hq hδ hζ hZ (half_pos hR) hS₀
  refine ⟨R,e/2,hR,hRmax.trans (min_le_left _ _),half_pos he,(half_lt_self he).le.trans heδ,?_⟩
  intro b hb hbe
  filter_upwards [ht₀.eventually_le_const htBound] with n htn
  intro E A D μ ν
  let p := (finRotate (l n+1)).symm
  let a := ginibreAngularIncrementWeight (q n)
  let T := ginibreCyclicCoordinateTransfer (k:=k+1) p a (1-a)
  let S := ginibreCyclicTransferDomain (k:=k+1) (J:=J[l n]) R
  have ht : 0<t n := htPos n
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
      0<crossoverCompactCyclicHaarJacobian (q n) (Z₀ n u) ∧
        ∀ i,0<ginibreUnitaryHeatReal (k+1) (t n) (u i) := by
    have heu : u∈B e := by by_contra h'; exact hu (hCutZero h')
    obtain ⟨v,_,hv⟩ := hJac (l n) (q n) (hq n) (Z₀ n u)
      (fun i ↦ (hSize n u i).trans ((half_lt_self hR).le.trans hRJ))
    refine ⟨?_,fun i ↦ ?_⟩
    change crossoverCompactCyclicHaarJacobian (q n) (Z₀ n u)=_ at hv
    rw [hv]
    exact mul_pos (ginibreCyclicAngularLinearJacobian_pos (k+1) (l n) (hq n).1 ((hq n).2.trans_lt hq₁)) (Real.exp_pos _)
    exact (div_pos_iff_of_pos_right
      (mul_pos (ginibreHeatGaussianPrefactor_pos (k+1) (t n) ht) (Real.exp_pos _))).mp
      (hHeat (t n) ht htn (ζ₀ (u i)) (hHerm _).1 (hHS _) (u i) (hLog _ (heu i)).2.symm).1
  obtain ⟨f,hf,hfSupport,hfOn,hMap⟩ := hTransport (l n) (q n) (hq n) (W n) ht ζ₀ (Z₀ n) hζ₀ (hZ₀ n)
    (fun u ↦ (hHerm u).1) (fun u hu ↦ (hLog u hu).2) (hSize n) (hTr n) (hTransfer n)
    c (continuous_ginibreAngularHeatCutoff _) (fun u ↦ (ginibreAngularHeatCutoff_mem_Icc e u).1)
    (fun u ⟨i,hi⟩ ↦ ginibreAngularHeatCutoff_eq_zero he u i hi) hPos
  obtain ⟨hS,hInj,_,hCover⟩ := hCover (l n) (q n) (hq n) R hR hRG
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
    ((hCont (l n) (q n) (hq n)).1.mono (fun _ hv i ↦ (hv i).trans hRC)))
  have hA : MeasurableSet A := by
    rw [show A=ES '' (TS ⁻¹' B b) by
      ext y
      constructor
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        exact ⟨⟨x,hx⟩,hx',rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,⟨x.property,hx⟩,rfl⟩]
    exact hEmb.measurableSet_image.mpr ((hB b).preimage hTS.measurable)
  let w := ginibreAngularAbsoluteLikelihood c (fun u ↦
    crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z₀ n u) (ζ₀ ∘ u) u)
  let ν₀ := ginibreSpectralHeatBridge (k+1) (t n) (l n)
  let C := ginibreSpectralHeatKernel (k+1) ((l n+1:ℝ)*t n) 1 * ENNReal.ofReal D⁻¹
  let d : Ω[k,l n]→ℝ≥0∞ := A.indicator (fun u ↦ ENNReal.ofReal (f u))
  have hd : Measurable d := hf.measurable.ennreal_ofReal.indicator hA
  have hVal (v : V[k,l n]) (hv : v∈S) (hBv : E (T v)∈B b) :
      d (E v)=ENNReal.ofReal (Real.exp
        (ginibreCyclicOrdinaryAngularAction p (W n) (q n) (ginibreCyclicCoordinateMatrix v)).re) := by
    unfold d
    rw [indicator_of_mem (show E v∈A from ⟨v,⟨hv,hBv⟩,rfl⟩),hfOn v hv,hCutOne hBv,one_mul]
  have hLeft : (μ.withDensity (fun u ↦ ENNReal.ofReal (f u))).restrict A=μ.withDensity d := by
    rw [restrict_withDensity hA,← withDensity_indicator hA]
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
  have hDensity :
      ((E ∘ Z₀ n) ⁻¹' A).indicator w = fun u ↦
        ENNReal.ofReal ((B b).indicator (fun y ↦ Real.exp
          (crossoverCompactChartLogAmplitude (t n) (W n) (q n) (Z n y) (ζ ∘ y) y)) u) := by
    funext u
    by_cases hub : u∈B b
    · have hue := hSmall hub
      have hLogEq : ζ₀ ∘ u=ζ ∘ u := funext fun i ↦ (hLog _ (hue i)).1
      have hmem : u∈(E ∘ Z₀ n) ⁻¹' A := (hpre u hue).mpr hub
      rw [indicator_of_mem hmem,indicator_of_mem hub]
      unfold w ginibreAngularAbsoluteLikelihood
      rw [hCutOne hub,one_mul]
      dsimp only
      rw [hAgree n u hue,hLogEq]
    · rw [indicator_of_notMem hub,ENNReal.ofReal_zero]
      by_cases hue : u∈B e
      · have hnot : u∉(E ∘ Z₀ n) ⁻¹' A := fun hy ↦ hub ((hpre u hue).mp hy)
        rw [indicator_of_notMem hnot]
      · have hZero : w u=0 := by
          unfold w ginibreAngularAbsoluteLikelihood
          rw [hCutZero hue,zero_mul,ENNReal.ofReal_zero]
        by_cases hmem : u∈(E ∘ Z₀ n) ⁻¹' A
        · rw [indicator_of_mem hmem,hZero]
        · rw [indicator_of_notMem hmem]
  have hOff : ν (B b)ᶜ=0 := by
    unfold ν
    rw [withDensity_apply _ (hB b).compl]
    exact setLIntegral_eq_zero (hB b).compl (fun u hu ↦ by
      rw [indicator_of_notMem (show u∉B b from hu),ENNReal.ofReal_zero]
      rfl)
  have hGood : ∀ᵐ u ∂ν,u∈B b := ae_iff.mpr hOff
  have hAE : E ∘ Z₀ n =ᵐ[ν] E ∘ Z n :=
    hGood.mono fun u hu ↦ congrArg E (hAgree n u (hSmall hu))
  refine ⟨hA,hGood.mono (fun u hu ↦ ?_),hGood.mono (fun u hu ↦ ?_),d,hd,fun y hy ↦ indicator_of_notMem hy _,hVal,?_⟩
  · rw [← hAgree n u (hSmall hu)]
    exact (hpre u (hSmall hu)).mpr hu
  · rw [← hAgree n u (hSmall hu)]
    exact hXS u
  · rw [← hLeft,hMap,Measure.restrict_smul,Measure.restrict_map hM hA,
      restrict_withDensity (hA.preimage hM),← withDensity_indicator (hA.preimage hM),hDensity]
    exact congrArg (fun ν₁ ↦ C • ν₁) (Measure.map_congr hAE)

end NHBandPoisson
