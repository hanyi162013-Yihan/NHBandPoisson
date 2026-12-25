module

public import NHBandPoisson.GinibreMicroscopicChartMark
public import NHBandPoisson.GinibreClosedAngularSpectralComparison

/-! The actual marked angular fiber has the heat normalization times
the orbital source at its first height, with a quantitative error. -/

@[expose] public noncomputable section

open Set MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)
local notation "H[" j "]" => complexUnitaryHaar (Fin j)

set_option maxHeartbeats 9500000 in
theorem exists_ginibreMarkedAngularComparison_uniform (k : ℕ) (hk : 0<k)
    {qMax aMax vMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1)
    (haMax : 0≤aMax) (hvMax : 0≤vMax) :
    ∃ R ε T η C : ℝ, 0<R ∧ 0<ε ∧ 0<T ∧ 0<η ∧ 0<C ∧
      ∀ (a : ℂ) (v : Fin k → ℂ), ‖a‖≤aMax → ‖v‖≤vMax →
      ∀ l : ℕ, 3≤l+1 → ∀ q ∈ Icc (0:ℝ) qMax, ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T → (l+1:ℝ)/W≤η →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let P := ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1))
      let Ω := Fin (l+1) → G[k]
      ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        Integrable (fun y : G[k] × (Fin l → G[k]) ↦ F (ginibreClosedIncrements y.2)*
          Complex.exp (ginibreCenteredMicroscopicTrace a v W
            (ginibreClosedHeightReadout y.1 (ginibreClosedIncrements y.2))))
          (H[k].prod (Measure.pi (fun _ : Fin l ↦ H[k]))) ∧
        ∀ U₀ : G[k],
        ∃ e : ℂ, ‖e‖≤C*(t+Real.sqrt ((l+1:ℝ)/W)) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x)*
          Complex.exp (ginibreCenteredMicroscopicTrace a v W
            (ginibreClosedHeightReadout U₀ (ginibreClosedIncrements x)))
            ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
          (P:ℂ)*(Complex.exp (ginibreOrbitalTrace (Matrix.diagonal v) U₀)+e) := by
  let B := 3/(2*(1-qMax))
  have hB : 0<B := by unfold B; positivity
  obtain ⟨r,s,hr,hs,hSource⟩ := exists_ginibreMicroscopicSource_heat_comparison_uniform
    k hk hq₀ hq₁ hB (show 0<(4:ℝ) by norm_num) haMax hvMax
  obtain ⟨r₀,hr₀,hMark⟩ := exists_ginibreMicroscopicJointChartMark k hk hq₀ hq₁
  obtain ⟨R,ε,T₁,C₁,b,D,ζ,hR,hRMax,hε,hT₁,hC₁,hb,hb₁,hD,hζ,hζNorm,hζExp,hζZero,hTest⟩ :=
    exists_ginibreClosedAngularSpectralTestComparison k hk hq₀ hq₁
      (show (1:ℝ)≤4 by norm_num) (lt_min hr hr₀) hs
  obtain ⟨T₂,η,C₂,hT₂,hη,hC₂,hSource⟩ := hSource b D hb hb₁ hD
  let T := min 1 (min T₁ T₂)
  let H := 2*(k:ℝ)^4*vMax^2
  let C := Real.exp H*(2*C₂+1+2*C₁)
  have hC : 0<C := by unfold C; positivity
  refine ⟨R,ε,T,η,C,hR,hε,lt_min zero_lt_one (lt_min hT₁ hT₂),hη,hC,?_⟩
  intro a v ha hv l hl q hq W hW τ t ht hWidth p β₀ β₁ A E S d P Ω
  have hl' : 1≤l := by omega
  have hτ : 0<τ := by unfold τ; have := hq.2.trans_lt hq₁; positivity
  have hTime : t≤1 := ht.trans (min_le_left _ _)
  have hT₁' : t≤T₁ := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT₂' : t≤T₂ := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτB : τ≤B/W := by
    have he : τ=3/(2*(1-q))/W := by rw [div_div]; unfold τ; ring
    rw [he]
    apply div_le_div_of_nonneg_right _ hW.le
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith [hq.2.trans_lt hq₁]) (by linarith [hq.2])
  let ν := ginibreSpectralHeatBridge k τ l
  let B₀ : Set Ω := {x | ∀ i, ginibreAngularStepEnergy (x i)<ε}
  let h := Real.sqrt ((l+1:ℝ)/W)
  have hPos : 0<h := by unfold h; positivity
  have hSq : h^2=(l+1:ℝ)/W := Real.sq_sqrt (by positivity)
  have ht₀ : 0≤t := by unfold t; positivity
  let : IsProbabilityMeasure ν := isProbabilityMeasure_ginibreSpectralHeatBridge k hτ l
  obtain ⟨ξ,u,θ,hξ,hNorm,hTrans,hMem,hXS,hu,hθ,⟨hExpI,hExpB⟩,hmI,hmL,_,hMarks⟩ :=
    hTest l hl' q hq W hW hT₁'
  let cut := ginibreAngularHeatCutoff (k:=k) (I:=Fin (l+1)) ε
  let m (x : Ω) := (cut x:ℂ)*ginibreComplexAngularMultiplier (u x) (θ x)
  let X (x : Ω) := ginibreCyclicCoordinateEncode (ξ x)
  obtain ⟨F,hF,hFS,hFOn,_⟩ := hMarks (fun _ ↦ 1) continuousOn_const
  obtain ⟨markAll,hmarkAll,hmarkAllOn⟩ := hMark l hl q hq R hR
    (hRMax.trans (min_le_right _ _)) a v W
  let c := @ginibreClosedIncrements (G[k]) _ l
  let μ := H[k].prod (Measure.pi (fun _ : Fin l ↦ H[k]))
  let fAll (y : G[k] × (Fin l → G[k])) := F (c y.2)*markAll (y.1,c y.2)
  have hc : Measurable c := measurable_ginibreClosedIncrements l
  let hBounds := BoundedContinuousFunction.mkOfCompact
    (⟨fun y : G[k] × Ω ↦ F y.2*markAll y,(hF.comp continuous_snd).mul hmarkAll⟩ : C(G[k] × Ω,ℂ))
  have hfAll : Integrable fAll μ := by
    refine (integrable_const ‖hBounds‖).mono'
      (((hF.measurable.comp (hc.comp measurable_snd)).mul
        (hmarkAll.measurable.comp (measurable_fst.prodMk (hc.comp measurable_snd)))).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    change ‖hBounds (y.1,c y.2)‖≤‖hBounds‖
    exact BoundedContinuousFunction.norm_coe_le_norm hBounds _
  have hfAllEq (U₀ : G[k]) (x : Fin l → G[k]) :
      fAll (U₀,x)=F (c x)*Complex.exp (ginibreCenteredMicroscopicTrace a v W
        (ginibreClosedHeightReadout U₀ (c x))) := by
    by_cases hx : c x∈E '' S
    · obtain ⟨z,hz,he⟩ := hx
      have hp : ginibreOrderedFinProduct (E z)=1 := by
        rw [he]
        exact ginibreOrderedFinProduct_closedIncrements _
      have he' : E z=c x := he
      have hm : markAll (U₀,E z)=Complex.exp (ginibreCenteredMicroscopicTrace a v W
        (ginibreClosedHeightReadout U₀ (E z))) := hmarkAllOn U₀ z hz hp
      unfold fAll
      dsimp only
      rw [← he',hm]
    · unfold fAll
      dsimp only
      rw [Function.support_subset_iff'.mp hFS _ hx,zero_mul,zero_mul]
  refine ⟨F,hF,hFS,fun x hx ↦ (hFOn x hx).trans (mul_one _),
    hfAll.congr (ae_of_all _ fun x ↦ hfAllEq x.1 x.2),?_⟩
  intro U₀
  let D₀ := Matrix.diagonal v
  let B₁ := ginibreOrbitalTrace D₀ U₀
  let mark (y : Ω) := markAll (U₀,y)
  have hmark : Continuous mark := hmarkAll.comp (continuous_const.prodMk continuous_id)
  obtain ⟨F₁,hF₁,hF₁S,hF₁On,hF₁Int⟩ := hMarks mark hmark.continuousOn
  let hHerm (x : Ω) (i : Fin (l+1)) := (hNorm x i).1
  obtain ⟨hγ,hClosed,hrSq,hrExp⟩ := hSource a v ha hv τ W hτ hW hτB l hl hT₂' hWidth q hq
    ε ζ hζ hζNorm hζExp hζZero ξ hξ hHerm
    (fun x i ↦ (hNorm x i).2.trans ((by linarith : R/2≤R).trans (hRMax.trans (min_le_left _ _)))) hTrans hMem U₀
  let γ (x : Ω) (i : Fin (l+1)) := ginibreHermitianExponential (ξ x i) (hHerm x i)
  let r (x : Ω) := ginibreCenteredMicroscopicTrace a v W (ginibreClosedHeightReadout U₀ (γ x))-B₁
  let f (x : Ω) := mark (γ x)
  have hEx (x : Ω) : E (X x)=γ x :=
    ginibreProductExponential_encode_of_exp (ξ x) (hHerm x) (γ x) (fun _ ↦ rfl)
  have hf : Measurable f := hmark.measurable.comp hγ
  have hr : Measurable r := ((measurable_ginibreCenteredMicroscopicTrace a v W).comp
    ((measurable_ginibreClosedHeightReadout l).comp (measurable_const.prodMk hγ))).sub measurable_const
  let markBound := BoundedContinuousFunction.mkOfCompact (⟨mark,hmark⟩ : C(Ω,ℂ))
  have hfB (x : Ω) : ‖f x‖≤‖markBound‖ := by
    change ‖markBound (γ x)‖≤‖markBound‖
    exact BoundedContinuousFunction.norm_coe_le_norm markBound (γ x)
  have hS₀ : MeasurableSet B₀ := by
    have he : B₀=⋂ i : Fin (l+1), {x : Ω | ginibreAngularStepEnergy (x i)<ε} := by
      ext x
      simp [B₀]
    rw [he]
    exact MeasurableSet.iInter (fun i ↦ measurableSet_lt
      (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const)
  have hEq : f =ᵐ[ν.restrict B₀] fun x ↦ Complex.exp (B₁+r x) := by
    filter_upwards [hClosed] with x hx
    have hcl : ginibreOrderedFinProduct (E (X x))=1 := by rw [hEx x]; exact hx
    have he : mark (E (X x))=Complex.exp (ginibreCenteredMicroscopicTrace a v W
        (ginibreClosedHeightReadout U₀ (E (X x)))) := hmarkAllOn U₀ (X x) (hXS x) hcl
    rw [hEx x] at he
    change f x=_
    unfold f
    rw [he]
    congr 1
    unfold r
    abel
  have hmBound (x : Ω) : ‖m x‖≤Real.exp |u x| := by
    unfold m ginibreComplexAngularMultiplier
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ginibreAngularHeatCutoff_mem_Icc ε x).1,
      Complex.norm_exp]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (ginibreAngularHeatCutoff_mem_Icc ε x).2).trans
      (Real.exp_le_exp.mpr (le_abs_self _))
  have hmOff (x : Ω) (hx : x∉B₀) : m x=0 := by
    obtain ⟨i,hi⟩ : ∃ i, ε≤ginibreAngularStepEnergy (x i) := by
      simpa only [B₀,mem_ofPred_eq,not_forall,not_lt] using hx
    unfold m cut
    rw [ginibreAngularHeatCutoff_eq_zero hε x i hi,Complex.ofReal_zero,zero_mul]
  have hEU : (∫⁻ x in B₀, ENNReal.ofReal (Real.exp (4*|u x|)) ∂ν)≤ENNReal.ofReal (1+C₁) := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
    have hI : Integrable (fun x ↦ Real.exp (4*|u x|)) ν := by
      refine (hExpI.add (integrable_const (1:ℝ))).congr (ae_of_all _ fun x ↦ ?_)
      exact sub_add_cancel _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have he : (∫ x, Real.exp (4*|u x|) ∂ν)=(∫ x, Real.exp (4*|u x|)-1 ∂ν)+1 := by
      rw [integral_sub hI (integrable_const _)]
      simp
    rw [he]
    have hct : C₁*t≤C₁ := mul_le_of_le_one_right hC₁.le hTime
    linarith only [hExpB,hct]
  have hMS : ‖(∫ x, m x*f x ∂ν)-Complex.exp B₁‖≤
      Real.exp B₁.re*((2*C₂+1+C₁)*h+C₁*(t+h)) := by
    have hh := norm_integral_microscopic_mark_sub_le ν B₀ hS₀ u r hu hr B₁ m f hmI hf hfB
      hmBound hmOff hEq hPos hC₂.le hC₂.le (by positivity : 0≤1+C₁)
      (by rw [hSq]; exact hrSq) hrExp hEU hmL
    exact hh.trans_eq (by ring)
  let error := (∫ x, m x*f x ∂ν)-Complex.exp B₁
  have hOrb : B₁.re≤H := (re_ginibreOrbitalTrace_le_drift D₀ U₀).trans
    (ginibreOrbitalDriftBound_diagonal_le v hv)
  have hBound : ‖error‖≤C*(t+h) := by
    refine hMS.trans ?_
    have h₁ : Real.exp B₁.re≤Real.exp H := Real.exp_le_exp.mpr hOrb
    have h₂ : (2*C₂+1+C₁)*h+C₁*(t+h)≤(2*C₂+1+2*C₁)*(t+h) := by
      have h₀ : 0≤(2*C₂+1+C₁)*t := by positivity
      nlinarith only [h₀]
    unfold C
    rw [mul_assoc]
    exact mul_le_mul h₁ h₂ (by positivity) (Real.exp_nonneg _)
  refine ⟨error,hBound,?_⟩
  have hF₁Eq (x : Fin l → G[k]) :
      F₁ (ginibreClosedIncrements x)=F (ginibreClosedIncrements x)*
        Complex.exp (ginibreCenteredMicroscopicTrace a v W
          (ginibreClosedHeightReadout U₀ (ginibreClosedIncrements x))) := by
    refine Eq.trans ?_ (hfAllEq U₀ x)
    change F₁ (c x)=F (c x)*mark (c x)
    by_cases hy : c x∈E '' S
    · obtain ⟨z,hz,he⟩ := hy
      have he' : E z=c x := he
      rw [← he']
      let w := (ginibreAngularHeatCutoff ε (E (A z)):ℂ)*
        Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix z))
      have hW' : F (E z)=w*1 := hFOn z hz
      calc
        F₁ (E z) = w*mark (E z) := hF₁On z hz
        _ = _ := by rw [hW',mul_one]
    · rw [Function.support_subset_iff'.mp hF₁S _ hy,Function.support_subset_iff'.mp hFS _ hy,zero_mul]
  simp_rw [← hF₁Eq]
  rw [hF₁Int]
  change (P:ℂ)*(∫ x, m x*mark (E (X x)) ∂ν)=(P:ℂ)*(Complex.exp B₁+error)
  simp only [hEx]
  change (P:ℂ)*(∫ x, m x*f x ∂ν)=(P:ℂ)*(Complex.exp B₁+error)
  unfold error
  congr 1
  abel


set_option maxHeartbeats 9500000 in
theorem exists_ginibreMarkedAngularComparison (k : ℕ) (hk : 0<k)
    {qMax : ℝ} (hq₀ : 0≤qMax) (hq₁ : qMax<1) (a : ℂ) (v : Fin k → ℂ) :
    ∃ R ε T η C : ℝ, 0<R ∧ 0<ε ∧ 0<T ∧ 0<η ∧ 0<C ∧
      ∀ l : ℕ, 3≤l+1 → ∀ q ∈ Icc (0:ℝ) qMax, ∀ W : ℝ, 0<W →
      let τ := 3/(2*W*(1-q))
      let t := (l+1:ℝ)*τ
      t≤T → (l+1:ℝ)/W≤η →
      let p := (finRotate (l+1)).symm
      let β₀ := ginibreAngularIncrementWeight q
      let β₁ := 1-β₀
      let A := ginibreCyclicCoordinateTransfer (k:=k) p β₀ β₁
      let E := @ginibreProductExponential k (Fin (l+1)) _
      let S := ginibreCyclicTransferDomain (k:=k) (J:=Fin (l+1)) R
      let d := (β₁^(l+1)-(-β₀)^(l+1))^(k*k)
      let P := ginibreUnitarySpectralHeatPeak k t/(d*(ginibreHeatGaussianPrefactor k τ)^(l+1))
      let Ω := Fin (l+1) → G[k]
      ∃ F : Ω → ℂ, Continuous F ∧ F.support⊆E '' S ∧
        (∀ x∈S, F (E x)=(ginibreAngularHeatCutoff ε (E (A x)):ℂ)*
          Complex.exp (ginibreCyclicOrdinaryAngularAction p W q (ginibreCyclicCoordinateMatrix x))) ∧
        Integrable (fun y : G[k] × (Fin l → G[k]) ↦ F (ginibreClosedIncrements y.2)*
          Complex.exp (ginibreCenteredMicroscopicTrace a v W
            (ginibreClosedHeightReadout y.1 (ginibreClosedIncrements y.2))))
          (H[k].prod (Measure.pi (fun _ : Fin l ↦ H[k]))) ∧
        ∀ U₀ : G[k],
        ∃ e : ℂ, ‖e‖≤C*(t+Real.sqrt ((l+1:ℝ)/W)) ∧
        (∫ x : Fin l → G[k], F (ginibreClosedIncrements x)*
          Complex.exp (ginibreCenteredMicroscopicTrace a v W
            (ginibreClosedHeightReadout U₀ (ginibreClosedIncrements x)))
            ∂Measure.pi (fun _ : Fin l ↦ H[k])) =
          (P:ℂ)*(Complex.exp (ginibreOrbitalTrace (Matrix.diagonal v) U₀)+e) := by
  obtain ⟨R,ε,T,η,C,hR,hε,hT,hη,hC,h⟩ := exists_ginibreMarkedAngularComparison_uniform k hk hq₀ hq₁
    (norm_nonneg a) (norm_nonneg v)
  exact ⟨R,ε,T,η,C,hR,hε,hT,hη,hC,h a v le_rfl le_rfl⟩

end NHBandPoisson
