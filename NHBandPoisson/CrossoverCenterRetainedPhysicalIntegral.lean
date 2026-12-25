module

public import NHBandPoisson.CrossoverCenterRetainedDensityCancellation
public import NHBandPoisson.CrossoverCenterRetainedClosure
public import NHBandPoisson.CrossoverCenterUncutMarkedIntegrand
public import NHBandPoisson.CrossoverCenterRetainedProductOrder
public import NHBandPoisson.GinibreRingRelativeUnitaryLinear

/-! Transport the actual regular pin, including its absolute mass, into
the common bounded-test reference measure. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "G[" k "]" => ComplexUnitary F[k]
local notation "Ω[" k "," l "]" => (J[l]→G[k])
local notation "S[" k "," l "]" => (J[l]→M[k])
local notation "C[" k "," l "]" => (J[l]→HermitianMatrixCoordinates (k+1)) × Ω[k,l]
local notation "X[" k "," l "]" => GinibreHermitianComponent (k+1) → RingIncrements (l+1)
local notation "V[" k "," l "]" => (J[l]×(F[k]×F[k])→ℝ)
local notation "I[" k "]" => FlagLowerEntry (k+1)→ℂ

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem CrossoverCenterAngularChart.exists_integral_retainedPhysicalPin
    {k : ℕ} {l W : ℕ→ℕ} {δ : ℝ}
    {ζ : G[k]→M[k]} {Z : ∀ n,Ω[k,l n]→V[k,l n]}
    (h : CrossoverCenterAngularChart (k+1) l δ ζ Z) (hδ : 0<δ)
    (hζ : Measurable ζ) (hZ : ∀ n,Measurable (Z n))
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop)
    (hL : ∀ᶠ n in atTop,3≤l n+1) {H RMax : ℝ} (hH : 0<H) (hMax : 0<RMax) :
    ∃ r R b₀ : ℝ, 0<r ∧ 0<R ∧ R≤RMax ∧ 0<b₀ ∧ b₀≤δ ∧
    ∀ b,0<b → b≤b₀ →
    ∀ᶠ n in atTop,
      let t := 3/(2*(W n:ℝ))
      let A := complexUnitaryHaar F[k]
      let ν := (ginibreSpectralHeatBridge (k+1) t (l n)).withDensity
        (fun u ↦ ENNReal.ofReal (crossoverCenterAngularCompactLikelihood b t ζ (Z n) u))
      let ρ := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1))
      let Q := ginibreFrameNormalizedTrueTangentMeasure k (l n) (W n) 0
      let η := (ENNReal.ofReal (Real.pi⁻¹))^Fintype.card (FlagLowerEntry (k+1)) • (volume : Measure I[k])
      let μ := crossoverSpatialFullRadialAngularMeasure k (l n) (W n)
      let θ := crossoverCenterRetainedOrdinaryCoefficient k (l n) (W n)
      let read (p : C[k,l n]) := (crossoverSpatialRadialRead k (l n) p.1,p.2)
      let T := ginibreCyclicHeightIncrements ⁻¹' crossoverCenterPhysicalAngularChart k (l n) R b
      MeasurableSet (crossoverCenterPhysicalAngularChart k (l n) R b) ∧
      ∀ (Sx : Set X[k,l n]) (Sv : Set I[k]) (Sr : Set S[k,l n]),
        MeasurableSet Sx → MeasurableSet Sv → MeasurableSet Sr →
        (∀ x∈Sx, (∀ i, ‖ginibreFrameAnchoredPrefix x i‖≤H ∧
            ‖(ginibreFrameAnchoredPrefix x i)⁻¹‖≤H) ∧
          (∀ i,ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i)≤r)) →
        (∀ R'∈Sr,∀ i,(R' i).PosDef ∧ ‖R' i-1‖≤r) →
        ∀ (d : F[k]→ℂ) (g : ℂ→ℂ), Measurable g →
          (∀ (a : ℝ), 0≤a → ∀ z,g (a • z)=a • g z) →
          ∀ j : (X[k,l n]×I[k])×Ω[k,l n]→ℂ, Measurable j →
          let p (z : (X[k,l n]×I[k])×C[k,l n]) :=
            j (z.1,z.2.2)*g (crossoverSpatialMicroscopicPinCoordinateWeight k (l n) (W n) z.1.1
              (crossoverSpatialPhysicalComplement z.1.1) d 0 z.1.2 z.2)
          let f (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) :=
            j ((z.2.2,z.1.2),ginibreClosedHeightReadout z.1.1 (crossoverCompactDecodedChartIncrements (Z n z.2.1.1))) *
              g (crossoverCenterUncutMarkedIntegrand (W n) d z.1.1 z.1.2
                (Z n z.2.1.1) z.2.1.2 z.2.2)
          let m := ((Q.prod η).prod μ).restrict ((Sx×ˢSv)×ˢ(read ⁻¹' (Sr×ˢT)))
          let m' := (A.prod (η.restrict Sv)).prod ((ν.prod (ρ.restrict Sr)).prod (Q.restrict Sx))
          ((∫ z,p z ∂m) = θ.toReal • ∫ z,f z ∂m') ∧
          (θ.toReal≠0 → Integrable p m → Integrable f m') := by
  classical
  obtain ⟨r,hr,hPin⟩ := exists_crossoverSpatialPhysicalPinWeight_eq_retainedOrdinaryDensity k hH
  obtain ⟨rD,hrD,hPos⟩ := exists_crossoverCenterRetainedOrdinaryDensity_pos k
  obtain ⟨R,b₁,hR,hRMax,hb₁,hbδ,HInt⟩ :=
    h.exists_integral_restrict_retainedPinReference hδ hζ hZ hW hWidth (lt_min hMax hrD)
  obtain ⟨e,he,heδ,HClosed⟩ := h.exists_ae_decoded_closed hδ hζ hZ
  let s := r/(k+1:ℝ)
  have hs : 0<s := by unfold s; positivity
  obtain ⟨f,ζ₀,Z₀,hf,hfδ,_,_,_,_,hAgree,hSize,_,_⟩ :=
    h.exists_small_extension hδ hζ hZ hs zero_lt_one
  let b₀ := min b₁ (min e f)
  refine ⟨r,R,b₀,hr,hR,hRMax.trans (min_le_left _ _),lt_min hb₁ (lt_min he hf),(min_le_left _ _).trans hbδ,?_⟩
  intro b hb hbb
  have hbe : b≤e := (hbb.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hbf : b≤f := (hbb.trans (min_le_right _ _)).trans (min_le_right _ _)
  filter_upwards [HInt b hb (hbb.trans (min_le_left _ _)),hL,hWidth.eventually_ge_atTop (k+1)] with n hn hnL hnW
  intro t A ν ρ Q η μ θ read T
  obtain ⟨hChart,hSupp,hI⟩ := hn
  refine ⟨hChart,?_⟩
  intro Sx Sv Sr hSx hSv hSr hX hR' d g hg hgSmul j hj p₀ f₀ mPhys mRef
  let P := X[k,l n]×I[k]
  let Ξ := P×(S[k,l n]×(G[k]×Ω[k,l n]))
  let σ := Q.prod η
  let γ (u : Ω[k,l n]) := crossoverCompactDecodedChartIncrements (Z n u)
  let Y (a : G[k]) (u : Ω[k,l n]) := ginibreClosedHeightReadout a (γ u)
  let U (z : Ξ) : P×(S[k,l n]×Ω[k,l n]) := (z.1,z.2.1,Y z.2.2.1 z.2.2.2)
  let V₀ (z : Ξ) := ((z.2.2.1,z.1.2),((z.2.2.2,z.2.1),z.1.1))
  let B := (Sx×ˢSv)×ˢ(Sr×ˢT)
  let E := (Sx×ˢSv)×ˢ(Sr×ˢ(univ : Set (G[k]×Ω[k,l n])))
  let D := crossoverCenterRetainedOrdinaryDensity k (l n) (W n) R b
  let p (z : P×(S[k,l n]×Ω[k,l n])) :=
    crossoverSpatialPhysicalPinWeight (W n) z.1.1 (crossoverSpatialPhysicalComplement z.1.1)
      d (schurFlagUpperOfSpectral d z.1.2) 0 z.2.1 z.2.2
  let F₀ (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) :=
    j ((z.2.2,z.1.2),Y z.1.1 z.2.1.1)*g (crossoverCenterUncutMarkedIntegrand (W n) d z.1.1 z.1.2
      (Z n z.2.1.1) z.2.1.2 z.2.2)
  have hT : MeasurableSet T := hChart.preimage measurable_ginibreCyclicHeightIncrements
  have hB : MeasurableSet B := (hSx.prod hSv).prod (hSr.prod hT)
  have hE : MeasurableSet E := (hSx.prod hSv).prod (hSr.prod MeasurableSet.univ)
  have hBP (z : P×(S[k,l n]×Ω[k,l n])) (hz : z∈B) :
      (∀ i,(z.2.1 i).PosDef) ∧ ginibreCyclicHeightIncrements z.2.2∈crossoverCenterPhysicalAngularChart k (l n) R b :=
    ⟨fun i ↦ (hR' _ hz.2.1 i).1,hz.2.2⟩
  have hA₀ : Measurable (fun z : P ↦ schurFlagUpperOfSpectral d z.2) :=
    (continuous_schurFlagUpperOfSpectral.comp (continuous_const.prodMk continuous_snd : Continuous
      (fun z : P ↦ (d,z.2)))).measurable
  have hA₁ : Measurable (fun z : P ↦ (z.1,schurFlagUpperOfSpectral d z.2)) :=
    measurable_fst.prodMk hA₀
  let E₁ := (X[k,l n]×M[k])×(S[k,l n]×Ω[k,l n])
  let E₂ := P×(S[k,l n]×Ω[k,l n])
  let g₁ (v : E₁) : ℂ := crossoverSpatialPhysicalPinWeight (W n) v.1.1
    (crossoverSpatialPhysicalComplement v.1.1) d v.1.2 0 v.2.1 v.2.2
  have hg₁ : Measurable g₁ := measurable_crossoverSpatialPhysicalPinWeight
    (k:=k) (l:=l n) (W n) crossoverSpatialPhysicalComplement
      measurable_crossoverSpatialPhysicalComplement d 0
  let g₂ (v : E₂) : E₁ := ((v.1.1,schurFlagUpperOfSpectral d v.1.2),v.2)
  have hg₂ : Measurable g₂ := hA₁.prodMap measurable_id
  have hp : Measurable p := by
    change Measurable (g₁ ∘ g₂)
    exact hg₁.comp hg₂
  let K (v : E₂) := j (v.1,v.2.2)*g (p v)
  have hK : Measurable K := (hj.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hg.comp hp)
  obtain ⟨hTransfer,hTransferInt⟩ := hI B hB hBP K hK
  have ht : 0<t := by unfold t; positivity [hW n]
  let ν₀ := ginibreSpectralHeatBridge (k+1) t (l n)
  let : IsProbabilityMeasure ν₀ := isProbabilityMeasure_ginibreSpectralHeatBridge (k+1) ht (l n)
  let : SFinite ν := Measure.withDensity.instSFinite (μ:=ν₀)
  let : SFinite (A.prod ν) := by infer_instance
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W n:ℝ) (W n) (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let : IsFiniteMeasure Q :=
    ⟨(ginibreFrameNormalizedTrueTangentMeasure_univ_le_one _ _ _ _).trans_lt ENNReal.one_lt_top⟩
  let : SFinite η := by unfold η; infer_instance
  let m := σ.prod (ρ.prod (A.prod ν))
  let m₀ := ((Q.restrict Sx).prod (η.restrict Sv)).prod ((ρ.restrict Sr).prod (A.prod ν))
  have hm₀ : m₀=m.restrict E := by
    unfold m₀ m σ E
    rw [Measure.prod_restrict (μ:=Q) (ν:=η),Measure.restrict_prod_eq_prod_univ (μ:=ρ) (ν:=A.prod ν),
      Measure.prod_restrict]
  have hLift : QuasiMeasurePreserving (fun z : Ξ ↦ z.2.2.2) m ν :=
    Measure.quasiMeasurePreserving_snd.comp
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
  have hClosed : ∀ᵐ u ∂ν,ginibreOrderedFinProduct (γ u)=1 := HClosed hbe n t
  have hSmall : ∀ᵐ u ∂ν,∀ i,‖ginibreCyclicCoordinateMatrix (Z n u) i‖≤r := by
    let S := {u : Ω[k,l n] | ∀ i,ginibreAngularStepEnergy (u i)<b}
    have hS : MeasurableSet S := by
      rw [show S=⋂ i : J[l n],{u : Ω[k,l n] | ginibreAngularStepEnergy (u i)<b} by ext; simp [S]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt
        (measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)) measurable_const
    have hNull : ν Sᶜ=0 := by
      unfold ν
      rw [withDensity_apply _ hS.compl]
      exact setLIntegral_eq_zero hS.compl fun u hu ↦ by
        unfold crossoverCenterAngularCompactLikelihood
        rw [indicator_of_notMem (show u∉S from hu),ENNReal.ofReal_zero]
        rfl
    filter_upwards [ae_iff.mpr hNull] with u (hu : u∈S) i
    rw [← hAgree n u (fun j ↦ (hu j).trans_le hbf)]
    refine (norm_ginibreL2Operator_le_card_mul_operator _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hSize n u i) (by positivity)).trans_eq ?_
    dsimp only [s]
    rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (k:ℝ)+1≠0)]
  have hGood := hLift.ae ((hSupp.and hClosed).and hSmall)
  have hInd : (U ⁻¹' B).indicator (fun z ↦ K (U z)/(D (U z).2).toReal)
      =ᵐ[m] E.indicator (F₀ ∘ V₀) := by
    filter_upwards [hGood] with z hz
    obtain ⟨⟨hγ,hC⟩,hZs⟩ := hz
    have hy : Y z.2.2.1 z.2.2.2∈T := by
      change ginibreCyclicHeightIncrements (Y z.2.2.1 z.2.2.2)∈crossoverCenterPhysicalAngularChart k (l n) R b
      unfold Y
      rw [ginibreCyclicHeightIncrements_readout _ _ hC]
      exact hγ
    have hzE : z∈U ⁻¹' B ↔ z∈E := by
      change (z.1∈Sx×ˢSv ∧ z.2.1∈Sr ∧ Y z.2.2.1 z.2.2.2∈T) ↔
        (z.1∈Sx×ˢSv ∧ z.2.1∈Sr ∧ z.2.2∈univ)
      simp only [hy,mem_univ,and_true]
    by_cases hmem : z∈E
    · rw [indicator_of_mem hmem,indicator_of_mem (hzE.mpr hmem)]
      have hG := crossoverSpatialPhysicalComplement_grams z.1.1
      have hEq := hPin hnL hnW z.1.1 z.2.2.1 (Z n z.2.2.2) z.2.1 d
        (schurFlagUpperOfSpectral d z.1.2) (crossoverSpatialPhysicalComplement z.1.1) R b hC hγ
        (fun i ↦ (hR' _ hmem.2.1 i).1.posSemidef) hG.1 hG.2
        (hX _ hmem.1.1).1 (fun i ↦ ⟨(hX _ hmem.1.1).2 i,hZs i,(hR' _ hmem.2.1 i).2⟩)
      change p (U z) = (D (U z).2).toReal •
        crossoverCenterUncutMarkedIntegrand (W n) d z.2.2.1 z.1.2 (Z n z.2.2.2) z.2.1 z.1.1 at hEq
      unfold K
      rw [hEq,hgSmul _ ENNReal.toReal_nonneg,Complex.real_smul]
      obtain ⟨hRad,hAng⟩ := hBP _ (hzE.mpr hmem)
      have hD : 0<(D (U z).2).toReal :=
        hPos hnW (hRMax.trans (min_le_right _ _)) (U z).2 hRad hAng
      rw [mul_left_comm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
      rfl
    · rw [indicator_of_notMem hmem,indicator_of_notMem (fun hz ↦ hmem (hzE.mp hz))]
  have hOrder := measurePreserving_crossoverCenterRetainedProductOrder
    (Q.restrict Sx) (η.restrict Sv) (ρ.restrict Sr) A ν
  let inv (z : (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n])) : Ξ :=
    ((z.2.2,z.1.2),(z.2.1.2,(z.1.1,z.2.1.1)))
  have hinv : Measurable inv :=
    (measurable_snd.snd.prodMk measurable_fst.snd).prodMk
      (measurable_snd.fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd.fst.fst))
  let e₀ : Ξ ≃ᵐ (G[k]×I[k])×((Ω[k,l n]×S[k,l n])×X[k,l n]) :=
    ⟨⟨V₀, inv, (fun _ ↦ rfl), (fun _ ↦ rfl)⟩, hOrder.measurable, hinv⟩
  have hUM : Measurable U := by
    exact measurable_id.prodMap (measurable_fst.prodMk
      ((measurable_ginibreClosedHeightReadout (l n)).comp
        (measurable_snd.fst.prodMk (measurable_crossoverCompactDecodedChartIncrements.comp
          ((hZ n).comp measurable_snd.snd)))))
  change (∫ z,p₀ z ∂mPhys) = θ.toReal • ∫ z in U ⁻¹' B,K (U z)/(D (U z).2).toReal ∂m at hTransfer
  rw [← integral_indicator (hB.preimage hUM),integral_congr_ae hInd,integral_indicator hE,← hm₀] at hTransfer
  constructor
  · exact hTransfer.trans (congrArg (θ.toReal • ·) (hOrder.integral_comp e₀.measurableEmbedding F₀))
  · intro hθ hpInt
    have hI₀ : Integrable (fun z ↦ K (U z)/(D (U z).2).toReal) (m.restrict (U ⁻¹' B)) :=
      hTransferInt hθ hpInt
    have hI₁ := ((integrable_indicator_iff (hB.preimage hUM)).mpr hI₀).congr hInd
    have hI₂ : Integrable (F₀ ∘ V₀) m₀ :=
      hm₀.symm ▸ (integrable_indicator_iff hE).mp hI₁
    exact (hOrder.integrable_comp_emb e₀.measurableEmbedding).mp hI₂

end NHBandPoisson
