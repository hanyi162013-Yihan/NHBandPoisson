module

public import NHBandPoisson.GinibreClosedAngularCutoffTransport
public import NHBandPoisson.GinibreSpectralBridgeIntegralWeight
public import NHBandPoisson.GinibreSpectralBridgeNonlinearPhase
public import NHBandPoisson.GinibreAngularHeatRatioMeasurable
public import NHBandPoisson.GinibreAngularHeatTilt
public import NHBandPoisson.GinibreAngularCutoffMultiplier

/-! The closed angular integral with a chart cutoff is the positive
normalized heat bridge times the exact endpoint prefactor and a small
complex multiplier. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)
local notation "M[" j "]" => Matrix (Fin j) (Fin j) ℂ
local notation "V[" k "," l "]" => (Fin (l+1) × (Fin k × Fin k) → ℝ)

set_option maxHeartbeats 9000000 in
theorem exists_ginibreClosedAngularSpectralTestComparison (k : ℕ) (hk : 0<k)
    {qMax P RMax SMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hP : 1≤P) (hRMax : 0<RMax)
    (hSMax : 0<SMax) :
    ∃ (R ε T C b D : ℝ) (ζ : G[k] → M[k]),
      0<R ∧ R≤RMax ∧ 0<ε ∧ 0<T ∧ 0<C ∧ 0≤b ∧ b<1 ∧ 0<D ∧ Measurable ζ ∧
      (∀ u, (ζ u).IsHermitian ∧ ‖ζ u‖≤SMax) ∧
      (∀ u, ginibreAngularStepEnergy u<ε → ginibreMatrixExponential (Complex.I • ζ u)=u.val) ∧
      (∀ u, ε≤ginibreAngularStepEnergy u → ζ u=0) ∧
      ∀ l : ℕ, 1≤l → ∀ q ∈ Icc (0:ℝ) qMax, ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let ν := ginibreSpectralHeatBridge k τ l
      let Ω := Fin (l+1) → G[k]
      ∃ (ξ : Ω → Fin (l+1) → M[k]) (u θ : Ω → ℝ),
        Measurable ξ ∧ (∀ x i, (ξ x i).IsHermitian ∧ ‖ξ x i‖≤R/2) ∧
        (∀ x, ginibreCyclicIncrementTransfer p β₀ β₁ (ξ x)=ζ ∘ x) ∧
        (∀ x i, ‖ξ x i‖≤D*ginibreGeometricMemory p b (fun j ↦ ‖ζ (x j)‖) i) ∧
        (∀ x, ginibreCyclicCoordinateEncode (ξ x)∈S) ∧
        Measurable u ∧ Measurable θ ∧
        (Integrable (fun x ↦ Real.exp (P*|u x|)-1) ν ∧
          (∫ x, Real.exp (P*|u x|)-1 ∂ν)≤C*t) ∧
        let M (x : Ω) := (ginibreAngularHeatCutoff ε x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)
        Integrable M ν ∧
        (∫ x, ‖M x-1‖ ∂ν)≤C*(t+Real.sqrt ((l+1:ℝ)/W)) ∧
        (∫ x, |(M x).re-1| ∂ν)≤C*(t+(l+1:ℝ)/W) ∧
        ∀ mark : Ω → ℂ, ContinuousOn mark (E '' S) →
        ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
          (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
            Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))*mark (E x)) ∧
          (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
            (ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1)):ℝ)*
              (∫ x, M x*mark (E (ginibreCyclicCoordinateEncode (ξ x))) ∂ν) := by
  obtain ⟨R,CJ,hR,hRle,hCJ,hTransport⟩ := exists_ginibreClosedAngularTestTransport k hk hq₀ hq₁ hRMax
  obtain ⟨t₀,s,ht₀,hs,hRatio⟩ := exists_ginibreAngularHeatRealError_le k
  let B := 3/(2*(1-qMax))
  have hB : 0<B := by unfold B; positivity
  let s₀ := Real.sqrt s/((k:ℝ)+1)
  let sMax := min s₀ SMax
  have hsMax : 0<sMax := lt_min (div_pos (Real.sqrt_pos.mpr hs) (by positivity)) hSMax
  obtain ⟨A,b,D,hA,hb,hb₁,hD,hNonlinear⟩ :=
    exists_ginibreSpectralHeatBridge_nonlinear_phase_le k hk hq₀ hq₁ (half_pos hR) hsMax hB
  obtain ⟨K,hK,hError⟩ := hRatio b D A CJ hb.le hb₁ hD.le hA.le hCJ.le
  obtain ⟨T₁,δ,C₁,hT₁,hδ,hC₁,hTilt⟩ := exists_ginibreSpectralHeatBridge_real_tilt_le k hk hB hK hP
  obtain ⟨T₂,ε,C₂,ζ,hT₂,hε,hεδ,hC₂,hζ,hHerm,hCut,hExp,hZero,hXi⟩ := hNonlinear δ hδ
  obtain ⟨T₃,C₃,hT₃,hC₃,hCutoff⟩ := exists_ginibreSpectralHeatBridge_cutoff_defect_le k hε
  let T := min t₀ (min T₁ (min T₂ T₃))
  let C := C₁+C₃+C₂+Real.sqrt C₂
  have hT : 0<T := lt_min ht₀ (lt_min hT₁ (lt_min hT₂ hT₃))
  have hC : 0<C := by unfold C; positivity
  refine ⟨R,ε,T,C,b,D,ζ,hR,hRle,hε,hT,hC,hb.le,hb₁,hD,hζ,
    fun x ↦ ⟨hHerm x,(hCut x).trans (min_le_right _ _)⟩,fun x hx ↦ (hExp x hx).2,hZero,?_⟩
  intro l hl q hq W hW τ t hSmall p β₀ β₁ a E S d ν Ω
  have hq' : 0<1-q := sub_pos.mpr (hq.2.trans_lt hq₁)
  have hτ : 0<τ := by unfold τ; positivity
  have hτB : τ≤B/W := by
    have he : τ=3/(2*(1-q))/W := by
      rw [div_div]
      unfold τ
      congr 1
      ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hW.le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hq.2])
  have hEqTime : W*(1-q)/3=1/(2*τ) := by unfold τ; field_simp
  have hTime : τ≤t₀ := by
    have hL : 1≤(l+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg l)
    exact ((one_mul τ).symm.le.trans (mul_le_mul_of_nonneg_right hL hτ.le)).trans
      (hSmall.trans (min_le_left _ _))
  have hTime₁ : t≤T₁ := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTime₂ : t≤T₂ := hSmall.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hTime₃ : t≤T₃ := hSmall.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  obtain ⟨ξ,hξ,hξNorm,hξTrans,hMem,hReal,hPhase⟩ := hXi l hl q hq
  obtain ⟨hd,hJCont,hJac,hTrans⟩ := hTransport l q hq
  let J := ginibreCyclicHaarJacobian (k:=k) p β₀ β₁
  let X (x : Ω) := ginibreCyclicCoordinateEncode (ξ x)
  obtain ⟨hXS,hFG⟩ := hTrans ε ζ hHerm (fun v hv ↦ (hExp v hv).2) ξ hξNorm hξTrans
  let Z (x : Ω) : Fin (l+1) → M[k] := ζ ∘ x
  let S₀ (x : Ω) := ginibreCyclicOrdinaryAngularAction p W q (ξ x)
  let θ (x : Ω) := (S₀ x).im
  let B₀ : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
  let U₀ (x : Ω) := ginibreAngularHeatRealError τ d (J (X x)) (S₀ x) (Z x) x
  let u := B₀.indicator U₀
  let cut := ginibreAngularHeatCutoff (k:=k) (I:=Fin (l+1)) ε
  let M (x : Ω) := (cut x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)
  have hB₀ : MeasurableSet B₀ := by
    have he : B₀=⋂ i : Fin (l+1), {x : Ω | ginibreAngularStepEnergy (x i)<ε} := by
      ext x
      simp [B₀]
    rw [he]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const)
  have hZ : Measurable Z :=
    measurable_pi_iff.mpr (fun i ↦ hζ.comp (measurable_pi_apply i))
  have hS₀ : Measurable S₀ := (measurable_ginibreCyclicOrdinaryAngularAction p W q).comp hξ
  have hθ : Measurable θ := Complex.continuous_im.measurable.comp hS₀
  let : BorelSpace (Fin (l+1) → M[k]) :=
    inferInstanceAs (BorelSpace (Fin (l+1) → Fin k → Fin k → ℂ))
  have hX : Measurable X := (continuous_ginibreCyclicCoordinateEncode k l).measurable.comp hξ
  have hJX : Measurable (fun x : Ω ↦ J (X x)) := by
    let X' (x : Ω) : S := ⟨X x,hXS x⟩
    have hX' : Measurable X' := hX.subtype_mk
    exact (continuousOn_iff_continuous_domRestrict.mp hJCont).measurable.comp hX'
  have hU : Measurable U₀ :=
    measurable_ginibreAngularHeatRealError k τ d _ S₀ Z id hJX hS₀ hZ measurable_id
  have hu : Measurable u := hU.indicator hB₀
  have hXmat (x : Ω) : ginibreCyclicCoordinateMatrix (X x)=ξ x :=
    funext (ginibreCyclicCoordinateMatrix_encode _ (fun i ↦ (hξNorm x i).1))
  have hHS (z : M[k]) (hz : ‖z‖≤sMax) : ginibreHilbertSchmidtSq z<s := by
    have h₁ : (k:ℝ)*sMax<Real.sqrt s := by
      refine (mul_le_mul_of_nonneg_left (min_le_left s₀ SMax) (by positivity)).trans_lt ?_
      unfold s₀
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr
      have hs' := Real.sqrt_pos.mpr hs
      nlinarith only [hs']
    calc
      _ ≤ (k:ℝ)^2*‖z‖^2 := ginibreHilbertSchmidtSq_le_operator z
      _ ≤ (k:ℝ)^2*sMax^2 := by gcongr
      _ = ((k:ℝ)*sMax)^2 := by ring
      _ < (Real.sqrt s)^2 := pow_lt_pow_left₀ h₁ (by positivity) (by decide)
      _ = s := Real.sq_sqrt hs.le
  have hPoint (x : Ω) (hx : x∈B₀) :
      0<J (X x) ∧ (∀ i, 0<ginibreUnitaryHeatReal k τ (x i)) ∧
        |U₀ x|≤K*(t+W*(∑ i, (ginibreAngularStepEnergy (x i))^2)+∑ i, ginibreAngularStepEnergy (x i)) := by
    have hj := hJac (X x) (hXS x)
    rw [hXmat] at hj
    have hR := hReal W hW.le x
    rw [hEqTime,one_div,mul_comm ((2*τ)⁻¹),← div_eq_mul_inv] at hR
    have h := hError p τ W d (J (X x)) hτ hTime hW.le hd (ξ x) (Z x) x (S₀ x)
      (fun i ↦ ⟨hHerm (x i),hHS _ (hCut (x i)),(hExp _ (hx i)).2.symm⟩)
      (hMem x) hj hR
    simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h
  have hBad (x : Ω) (hx : ∃ i, ε≤ginibreAngularStepEnergy (x i)) : u x=0 := by
    obtain ⟨i,hi⟩ := hx
    have hb : x∉B₀ := fun h ↦ (not_lt.mpr hi) (h i)
    exact indicator_of_notMem hb _
  obtain ⟨hEI,hEB,hRealI,hRealB⟩ :=
    hTilt ε hεδ τ W hτ hW hτB l hl hTime₁ u hu
      (fun x hx ↦ by
        have hx' : x∈B₀ := hx
        rw [show u x=U₀ x from indicator_of_mem hx' _]
        exact (hPoint x hx').2.2) hBad
  obtain ⟨hθI,hθB⟩ := hPhase τ W hτ hW hτB hTime₂
  obtain ⟨hCutI,hCutB⟩ := hCutoff τ hτ l hl hTime₃
  have hcut : Measurable cut := (continuous_ginibreAngularHeatCutoff ε).measurable
  obtain ⟨hMI,hML,hMR⟩ := ginibreAngularCutoffMultiplier_integral_bounds (μ:=ν) u θ cut
    hu.aestronglyMeasurable hθI hcut.aestronglyMeasurable (ginibreAngularHeatCutoff_mem_Icc ε) hRealI hCutI
  have ht : 0≤t := by unfold t; positivity
  have hL : 0≤(l+1:ℝ)/W := by positivity
  have hC₁' : C₁≤C := by unfold C; linarith [Real.sqrt_nonneg C₂]
  have hCt : C₁+C₃≤C := by unfold C; linarith [Real.sqrt_nonneg C₂]
  have hCc : Real.sqrt C₂≤C := by unfold C; linarith
  have hCr : C₂/2≤C := by unfold C; linarith [Real.sqrt_nonneg C₂]
  have hML' : (∫ x, ‖M x-1‖ ∂ν)≤C*(t+Real.sqrt ((l+1:ℝ)/W)) := by
    have hi := Real.sqrt_le_sqrt hθB
    have he : C₂*(l+1:ℝ)/W=C₂*((l+1:ℝ)/W) := by ring
    rw [he,Real.sqrt_mul hC₂.le] at hi
    calc
      _ ≤ C₁*t+(Real.sqrt C₂*Real.sqrt ((l+1:ℝ)/W))+C₃*t :=
        hML.trans (add_le_add (add_le_add hRealB hi) hCutB)
      _ = (C₁+C₃)*t+Real.sqrt C₂*Real.sqrt ((l+1:ℝ)/W) := by ring
      _ ≤ C*t+C*Real.sqrt ((l+1:ℝ)/W) := by gcongr
      _ = _ := by ring
  have hMR' : (∫ x, |(M x).re-1| ∂ν)≤C*(t+(l+1:ℝ)/W) := by
    calc
      _ ≤ C₁*t+(C₂*(l+1:ℝ)/W)/2+C₃*t :=
        hMR.trans (add_le_add (add_le_add hRealB (div_le_div_of_nonneg_right hθB (by norm_num))) hCutB)
      _ = (C₁+C₃)*t+(C₂/2)*((l+1:ℝ)/W) := by ring
      _ ≤ C*t+C*((l+1:ℝ)/W) := by gcongr
      _ = _ := by ring
  refine ⟨ξ,u,θ,hξ,hξNorm,hξTrans,hMem,hXS,hu,hθ,⟨hEI,hEB.trans (mul_le_mul_of_nonneg_right hC₁' ht)⟩,
    hMI,hML',hMR',?_⟩
  intro mark hmark
  obtain ⟨F,G,hF,hG,hFS,hFOn,hGOn,hCOV⟩ := hFG W cut (continuous_ginibreAngularHeatCutoff ε)
    (fun u ⟨i,hi⟩ ↦ ginibreAngularHeatCutoff_eq_zero hε u i hi) mark hmark
  refine ⟨F,hF,hFS,hFOn,?_⟩
  let V (x : Ω) := M x*mark (E (X x))
  let v := d*(ginibreHeatGaussianPrefactor k τ)^(l+1)
  let Q (x : Ω) := ∏ i, ginibreUnitaryHeatReal k τ (x i)
  have hMM : Measurable M :=
    (Complex.continuous_ofReal.measurable.comp hcut).mul
      (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hu).add
        ((Complex.continuous_ofReal.measurable.comp hθ).const_mul Complex.I)))
  have hV : Measurable V := by
    let e (x : Ω) : E '' S := ⟨E (X x),mem_image_of_mem E (hXS x)⟩
    have he : Measurable e := (continuous_ginibreProductExponential.measurable.comp hX).subtype_mk
    exact hMM.mul ((continuousOn_iff_continuous_domRestrict.mp hmark).measurable.comp he)
  have hGG (x : Ω) : G x=((Q x/v:ℝ):ℂ)*V x := by
    by_cases hx : x∈B₀
    · obtain ⟨hJ,hHeat,_⟩ := hPoint x hx
      have he : Complex.exp (S₀ x)/(J (X x):ℂ)=
          ((Q x/v:ℝ):ℂ)*ginibreComplexAngularMultiplier (U₀ x) (θ x) := by
        simpa only [Fintype.card_fin] using
          (exp_div_ginibreAngularHeatJacobian_eq hτ hd hJ (S₀ x) (Z x) x hHeat)
      calc
        _ = (cut x:ℂ)*(Complex.exp (S₀ x)/(J (X x):ℂ))*mark (E (X x)) := hGOn x
        _ = _ := by
          unfold V M
          rw [he,show u x=U₀ x from indicator_of_mem hx _]
          ring
    · have hex : ∃ i, ε≤ginibreAngularStepEnergy (x i) := by simpa only [B₀,mem_ofPred_eq,not_forall,not_lt] using hx
      obtain ⟨i,hi⟩ := hex
      have he : cut x=0 := ginibreAngularHeatCutoff_eq_zero hε x i hi
      rw [hGOn x]
      unfold V M
      simp only [he,Complex.ofReal_zero,zero_mul,mul_zero]
  let μ := Measure.pi (fun _ : Fin l ↦ H[k])
  let c := @ginibreClosedIncrements (G[k]) _ l
  change (∫ x, F (c x) ∂μ)=_
  calc
    _ = ∫ x, G (c x) ∂μ := hCOV
    _ = ((v⁻¹:ℝ):ℂ)*(∫ x, (Q (c x):ℂ)*V (c x) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        change G (c x)=((v⁻¹:ℝ):ℂ)*((Q (c x):ℂ)*V (c x))
        rw [hGG,div_eq_mul_inv,Complex.ofReal_mul]
        ring
    _ = _ := by
      rw [← integral_ginibreSpectralHeatBridge_eq_weighted k l hτ V hV]
      change ((v⁻¹:ℝ):ℂ)*((ginibreUnitarySpectralHeatPeak k t:ℂ)*(∫ x, V x ∂ν))=
        ((ginibreUnitarySpectralHeatPeak k t/v:ℝ):ℂ)*(∫ x, V x ∂ν)
      rw [← mul_assoc,← Complex.ofReal_mul,div_eq_mul_inv,mul_comm v⁻¹]


set_option maxHeartbeats 9000000 in
theorem exists_ginibreClosedAngularSpectralComparison (k : ℕ) (hk : 0<k)
    {qMax P RMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (hP : 1≤P) (hRMax : 0<RMax) :
    ∃ R ε T C : ℝ, 0<R ∧ R≤RMax ∧ 0<ε ∧ 0<T ∧ 0<C ∧
      ∀ l : ℕ, 1≤l → ∀ q ∈ Icc (0:ℝ) qMax, ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let ν := ginibreSpectralHeatBridge k τ l
      let Ω := Fin (l+1) → G[k]
      ∃ (F : Ω → ℂ) (u θ : Ω → ℝ), Continuous F ∧ F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        Measurable u ∧ Measurable θ ∧
        (Integrable (fun x ↦ Real.exp (P*|u x|)-1) ν ∧
          (∫ x, Real.exp (P*|u x|)-1 ∂ν)≤C*t) ∧
        let M (x : Ω) := (ginibreAngularHeatCutoff ε x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)
        Integrable M ν ∧
        (∫ x, ‖M x-1‖ ∂ν)≤C*(t+Real.sqrt ((l+1:ℝ)/W)) ∧
        (∫ x, |(M x).re-1| ∂ν)≤C*(t+(l+1:ℝ)/W) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x) ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
          (ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1)):ℝ)*
            (∫ x, M x ∂ν) := by
  obtain ⟨R,ε,T,C,b,D,ζ,hR,hRMax',hε,hT,hC,hb,hb₁,hD,hζ,hζNorm,hζExp,hζZero,h⟩ :=
    exists_ginibreClosedAngularSpectralTestComparison k hk hq₀ hq₁ hP hRMax zero_lt_one
  refine ⟨R,ε,T,C,hR,hRMax',hε,hT,hC,?_⟩
  intro l hl q hq W hW τ t hSmall p β₀ β₁ A E S d ν Ω
  obtain ⟨ξ,u,θ,hξ,hNorm,hTrans,hMem,hXS,hu,hθ,hExp,hI,hL,hReal,hTest⟩ := h l hl q hq W hW hSmall
  obtain ⟨F,hF,hFS,hOn,hEq⟩ := hTest (fun _ ↦ 1) continuousOn_const
  refine ⟨F,u,θ,hF,hFS,?_,hu,hθ,hExp,hI,hL,hReal,?_⟩
  · simpa only [mul_one] using hOn
  · simpa only [mul_one] using hEq

end NHBandPoisson
