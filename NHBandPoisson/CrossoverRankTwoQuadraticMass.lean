module

public import NHBandPoisson.CrossoverQuadraticFrameAllRankLimit
public import NHBandPoisson.CrossoverRankOneDiagonalBridge
public import NHBandPoisson.CrossoverRankTwoShearReturn
public import NHBandPoisson.CrossoverShearReturnMarginal
public import NHBandPoisson.WeakMeasureUniformMoment

/-! The finite rank-two positive quadratic reference has total mass
tending to one in the critical scaling. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "B" => C(unitInterval,ℝ)
local notation "Z" => X[1]×B
local notation "R" => Matrix (Fin 1×Fin 2) (Fin 1×Fin 2) ℝ

private theorem coe_mass_crossoverFiniteReturnWeightedProjection {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure (X×ℝ)) (hI : Integrable (Prod.snd : X×ℝ→ℝ) (Q:Measure (X×ℝ)))
    (h₀ : ∀ᵐ x : X×ℝ ∂(Q:Measure (X×ℝ)),0≤x.2) :
    ((crossoverFiniteReturnWeightedProjection Q hI).mass:ℝ)=∫ x : X×ℝ,x.2 ∂(Q:Measure (X×ℝ)) := by
  have h := lintegral_crossoverFiniteReturnWeightedProjection Q hI (fun _ ↦ 1) measurable_const
  rw [lintegral_const,one_mul,← FiniteMeasure.ennreal_mass] at h
  simp only [mul_one] at h
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hI.aestronglyMeasurable,← h,ENNReal.coe_toReal]

set_option maxHeartbeats 14800000 in
theorem tendsto_crossoverRankTwoQuadraticMass_one
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (hFin₁ : ∀ n,ginibreFrameQuadraticTangentMeasure 0 (l n) (q n) (W n) univ<⊤)
    (hFin₂ : ∀ n,ginibreFrameQuadraticTangentMeasure 1 (l n) (q n) (W n) univ<⊤) :
    Tendsto (fun n ↦ ((crossoverQuadraticFramePathMeasure 1 (l n) (q n) (W n) (hFin₂ n)).mass:ℝ))
      atTop (𝓝 1) := by
  let T := 3*τ/(2*(1-q₀))
  have hT : 0<T := by unfold T; positivity
  let J (b : B) := (crossoverRankOneLogVector b,crossoverRankOnePositivePath b)
  have hJ : Continuous J := continuous_crossoverRankOneLogVector.prodMk continuous_crossoverRankOnePositivePath
  let D := crossoverBrownianBridgePathLaw (T/4)
  let S := D.prod D
  let E (p : B×B) : Z := (J p.2,p.1)
  have hE : Continuous E := (hJ.comp continuous_snd).prodMk continuous_fst
  let A₁ (n : ℕ) := crossoverQuadraticFramePathMeasure 0 (l n) (q n) (W n) (hFin₁ n)
  let L₁ (n : ℕ) := crossoverQuadraticFrameArrayMeasure 0 (l n) (q n) (W n) (hFin₁ n)
  let b (n : ℕ) := (crossoverQuadraticDiagonalLaw (l n) (q n) (W n)).map (ringIncrementPathReadout (l n+1) (1/2))
  let μ (n : ℕ) := (A₁ n).normalize.prod (b n)
  let μ₀ := (D.map J).prod D
  have hA₁ (n : ℕ) : A₁ n=(crossoverQuadraticRankOneStateLaw (l n) (q n) (W n)).toFiniteMeasure :=
    crossoverQuadraticFramePathMeasure_rankOne (l n) (q n) (W n) (hFin₁ n)
  have hMass₁ (n : ℕ) : (A₁ n).mass=1 := by rw [hA₁,ProbabilityMeasure.mass_toFiniteMeasure]
  have hMassL (n : ℕ) : (L₁ n).mass=1 := by
    rw [← crossoverQuadraticFramePathMeasure_mass 0 (l n) (q n) (W n) (hFin₁ n),hMass₁]
  have hALim : Tendsto (fun n ↦ (A₁ n).normalize) atTop (𝓝 (D.map J)) := by
    have h := tendsto_crossoverQuadraticRankOneStateLaw q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
    change Tendsto (fun n ↦ crossoverQuadraticRankOneStateLaw (l n) (q n) (W n)) atTop
      (𝓝 (((crossoverHermitianComponentBridgeLaw 1 T).map
        (fun x : GinibreHermitianComponent 1→B ↦ (1/2:ℝ) • x (.inl 0))).map J)) at h
    rw [map_crossoverHermitianComponentBridgeLaw_rankOne_log T] at h
    exact h.congr fun n ↦ by rw [hA₁,ProbabilityMeasure.toFiniteMeasure_normalize_eq_self]
  have hbLim : Tendsto b atTop (𝓝 D) := by
    have h := tendsto_crossoverQuadraticDiagonalReadout q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ.le hRatio
    change Tendsto b atTop (𝓝 ((crossoverBrownianBridgePathLaw T).map (fun p : B ↦ (1/2:ℝ) • p))) at h
    rwa [map_crossoverBrownianBridgePathLaw_half T] at h
  have hμ : Tendsto μ atTop (𝓝 μ₀) := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (hALim.prodMk_nhds hbLim)
  have hμ₀ : μ₀=S.map E := by
    apply ProbabilityMeasure.toMeasure_injective
    have hSwap : (S:Measure (B×B)).map Prod.swap=(S:Measure (B×B)) := by
      rw [ProbabilityMeasure.toMeasure_prod,Measure.prod_swap]
    calc
      (μ₀:Measure Z)=(S:Measure (B×B)).map (Prod.map J id) := by
        change (((D.map J).prod D):Measure Z)=_
        rw [ProbabilityMeasure.toMeasure_prod,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
          ← Measure.map_id (μ:=(D:Measure B))]
        rw [Measure.map_prod_map _ _ hJ.measurable measurable_id]
        rw [Measure.map_id]
      _ = ((S:Measure (B×B)).map Prod.swap).map (Prod.map J id) := by rw [hSwap]
      _ = (S.map E:Measure Z) := by
        rw [Measure.map_map (hJ.measurable.prodMap measurable_id) measurable_swap,ProbabilityMeasure.toMeasure_map]
        rfl
  let w := crossoverTriangularShearWeight 1
  have hw : Continuous w := continuous_crossoverTriangularShearWeight 1
  have hTri (x : Z) (t : unitInterval) : (w (x,t)).IsLowerTriangular :=
    (crossoverTriangularShearWeight_lower_and_diag 1 (x,t)).1
  have hPos (x : Z) (t : unitInterval) (i : Fin 1) : 0<(w (x,t) i i).re := by
    change 0<(crossoverTriangularShearWeight 1 (x,t) i i).re
    rw [(crossoverTriangularShearWeight_lower_and_diag 1 (x,t)).2 i,Complex.ofReal_re]
    exact Real.exp_pos _
  let A (n : ℕ) := crossoverCyclicShearReferenceCovariance 1 (l n) (q n) (W n)
  let t := 3*(τ/2)/(2*(1-q₀))
  have ht : t=T/2 := by unfold t T; ring
  have hA : Tendsto A atTop (𝓝 (t • (1:R))) :=
    tendsto_crossoverCyclicShearReferenceCovariance 1 l q W hq₀' hQL hRatio
  obtain ⟨Q₀,hMesh,hR₀,hReturn⟩ := exists_tendsto_crossoverCyclicShearReturnLaw 1 (by omega)
    μ hμ w hw hTri hPos q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio A hA
  let F (n : ℕ) (x : Z) := crossoverGaussianReturnDensityRatio (A n)
    (crossoverMatrixRowEndpointCrossMoment (crossoverCyclicComplexShearFiberLaw 1 (l n) (q n) (W n)
      (fun u ↦ w (x,u))) 1)
  let F₀ (x : Z) := crossoverGaussianReturnDensityRatio (t • (1:R)) (crossoverMatrixRowEndpointCrossMoment (Q₀ x) 1)
  let Q (n : ℕ) := crossoverQuadraticArrayProposal 0 (l n) (q n) (W n) (hFin₁ n)
  have hRead (n : ℕ) : (Q n).map Prod.snd=(μ n).map (F n) := by
    let ν := crossoverQuadraticDriverLaw 1 (l n) (q n) (W n)
    let J := crossoverQuadraticStateRankMap 1 (l n) (q n) (W n)
    have hJ : Measurable J := measurable_crossoverQuadraticStateRankMap _ _ _ _
    have hy : Measurable (fun x : Z ↦ (x,(0:EuclideanSpace ℝ (Fin (l n+1)×(Fin 1×Fin 2))))) :=
      measurable_id.prodMk measurable_const
    have hF : Measurable (F n) := measurable_snd.comp (hJ.comp hy)
    rw [show Q n=((μ n).prod ν).map J from
      crossoverQuadraticArrayProposal_eq_stateProposal 0 (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin₁ n)]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd hJ]
    change (((μ n).prod ν):Measure (Z×EuclideanSpace ℝ (Fin (l n+1)×(Fin 1×Fin 2)))).map
      (F n ∘ Prod.fst)=_
    rw [← Measure.map_map hF measurable_fst,ProbabilityMeasure.toMeasure_prod,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hReturn' : Tendsto (fun n ↦ (Q n).map Prod.snd) atTop (𝓝 (μ₀.map F₀)) :=
    hReturn.congr fun n ↦ (hRead n).symm
  have hR₀' : Continuous F₀ := hR₀
  have hVal (p : B×B) : F₀ (E p)=crossoverBrownianScalarReturn (p.1-p.2) := by
    let v (u : unitInterval) := w (E p,u)
    have hv : Continuous v := hw.comp (continuous_const.prodMk continuous_id)
    have hd (u : unitInterval) : v u 0 0=(Real.exp ((p.1-p.2) u):ℂ) :=
      (crossoverTriangularShearWeight_lower_and_diag 1 (E p,u)).2 0
    exact crossoverBrownianShearFiber_finOne_return (ht.symm ▸ half_pos hT) v hv _ hd (hMesh (E p))
  have hMean : (∫ r : ℝ,r ∂(μ₀.map F₀:Measure ℝ))=1 := by
    change (∫ r : ℝ,id r ∂(μ₀.map F₀:Measure ℝ))=1
    rw [ProbabilityMeasure.toMeasure_map,integral_map hR₀'.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
    change (∫ x,F₀ x ∂(μ₀:Measure Z))=1
    rw [hμ₀,ProbabilityMeasure.toMeasure_map,
      integral_map hE.measurable.aemeasurable hR₀'.aestronglyMeasurable]
    change (∫ p : B×B,F₀ (E p) ∂(S:Measure (B×B)))=1
    simp only [hVal,ProbabilityMeasure.toMeasure_prod,S,D]
    exact integral_crossoverBrownianScalarReturn_sub_eq_one (by positivity) (by positivity)
  have hNonneg (n : ℕ) : ∀ᵐ x : X[2]×ℝ ∂(Q n:Measure (X[2]×ℝ)),0≤x.2 :=
    ae_crossoverQuadraticArrayProposal_nonneg 0 (l n) (hq n) hδ hδ' (hBulk n) (hW n) (hFin₁ n)
  have hI (n : ℕ) : Integrable (Prod.snd : X[2]×ℝ→ℝ) (Q n:Measure (X[2]×ℝ)) := by
    obtain ⟨C,hC,H⟩ := exists_lintegral_pow_crossoverQuadraticArrayProposal_le
      (H:=(l n+1:ℝ)/W n) hδ hδ' 0 1
    have h := H (hq n) (hBulk n) (hW n) le_rfl (hFin₁ n)
    change _≤((L₁ n).mass:ℝ≥0∞)⁻¹*C at h
    rw [hMassL,ENNReal.coe_one,inv_one,one_mul] at h
    simpa only [pow_one] using (integral_pow_and_integrable_crossoverQuadraticReturn _ 1 (hNonneg n) hC h).1
  obtain ⟨C,hC,H⟩ := exists_lintegral_pow_crossoverQuadraticArrayProposal_le (H:=τ+1) hδ hδ' 0 2
  let Ξ (n : ℕ) := ((Q n).map Prod.snd:Measure ℝ)
  let Ξ₀ := (μ₀.map F₀:Measure ℝ)
  have hSq : ∀ᶠ n in atTop,Integrable (fun r : ℝ ↦ (max 0 r)^2) (Ξ n) ∧
      (∫ r : ℝ,(max 0 r)^2 ∂Ξ n)≤C.toReal := by
    filter_upwards [hRatio.eventually_le_const (lt_add_one τ)] with n hn
    have h := H (hq n) (hBulk n) (hW n) hn (hFin₁ n)
    change _≤((L₁ n).mass:ℝ≥0∞)⁻¹*C at h
    rw [hMassL,ENNReal.coe_one,inv_one,one_mul] at h
    obtain ⟨h₂,h₂'⟩ := integral_pow_and_integrable_crossoverQuadraticReturn _ 2 (hNonneg n) hC h
    have hs : Continuous (fun r : ℝ ↦ (max 0 r)^2) := (continuous_const.max continuous_id).pow _
    unfold Ξ
    rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hs.aestronglyMeasurable measurable_snd.aemeasurable,
      integral_map measurable_snd.aemeasurable hs.aestronglyMeasurable]
    have he : (fun x : X[2]×ℝ ↦ (max 0 x.2)^2)=ᵐ[(Q n:Measure (X[2]×ℝ))]
        (fun x : X[2]×ℝ ↦ x.2^2) := (hNonneg n).mono fun x hx ↦ by
      change (max 0 x.2)^2=x.2^2
      rw [max_eq_right hx]
    exact ⟨h₂.congr he.symm,(integral_congr_ae he).trans_le h₂'⟩
  have hCut (n : ℕ) : (fun r : ℝ ↦ max 0 r)=ᵐ[Ξ n] id := by
    unfold Ξ
    change ∀ᵐ r : ℝ ∂((Q n).map Prod.snd:Measure ℝ),max 0 (id r)=id r
    rw [ProbabilityMeasure.toMeasure_map,ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (measurable_const.max measurable_id) measurable_id)]
    exact (hNonneg n).mono fun x hx ↦ max_eq_right hx
  have hCut₀ : (fun r : ℝ ↦ max 0 r)=ᵐ[Ξ₀] id := by
    unfold Ξ₀
    change ∀ᵐ r : ℝ ∂(μ₀.map F₀:Measure ℝ),max 0 (id r)=id r
    rw [ProbabilityMeasure.toMeasure_map,ae_map_iff hR₀'.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_const.max measurable_id) measurable_id)]
    exact ae_of_all _ fun x ↦ max_eq_right (Real.sqrt_nonneg _)
  have hInt₀ : Integrable (id:ℝ→ℝ) Ξ₀ :=
    Integrable.of_integral_ne_zero (by change (∫ r : ℝ,r ∂Ξ₀)≠0; rw [hMean]; norm_num)
  have hInt (n : ℕ) : Integrable (id:ℝ→ℝ) (Ξ n) := by
    unfold Ξ
    rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure continuous_id.aestronglyMeasurable measurable_snd.aemeasurable]
    exact hI n
  have h := tendsto_integral_of_weakProbability_of_eventually_integrable_and_square_bound hReturn'
    (continuous_const.max continuous_id : Continuous (fun r : ℝ ↦ max 0 r))
    (fun _ ↦ le_max_left _ _) (hInt₀.congr hCut₀.symm) (Eventually.of_forall fun n ↦ (hInt n).congr (hCut n).symm) hSq
  have hV : (∫ r : ℝ,max 0 r ∂Ξ₀)=1 := (integral_congr_ae hCut₀).trans hMean
  rw [hV] at h
  refine h.congr fun n ↦ ?_
  rw [integral_congr_ae (hCut n)]
  unfold Ξ
  rw [ProbabilityMeasure.toMeasure_map,integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable]
  have hStep := crossoverQuadraticFramePathMeasure_eq_weightedProposal 0 (l n) (hq n) hδ hδ' (hBulk n)
    (hW n) (hFin₁ n) (hFin₂ n) (hI n)
  change crossoverQuadraticFramePathMeasure 1 (l n) (q n) (W n) (hFin₂ n)=
    (A₁ n).mass • crossoverFiniteReturnWeightedProjection (Q n) (hI n) at hStep
  rw [hStep,hMass₁,one_smul,coe_mass_crossoverFiniteReturnWeightedProjection (Q n) (hI n) (hNonneg n)]
  rfl

theorem exists_crossoverRankTwoQuadraticLimit_mass_one
    (q : ℕ→ℝ) {q₀ δ τ : ℝ} (hq₀ : 0≤q₀) (hq₀' : q₀<1) (hδ : 0<δ) (hδ' : δ≤1)
    (hq : ∀ n,0≤q n) (hBulk : ∀ n,q n≤1-δ) (hQL : Tendsto q atTop (𝓝 q₀))
    (l : ℕ→ℕ) (hL : Tendsto l atTop atTop) (W : ℕ→ℝ) (hW : ∀ n,0<W n)
    (hτ : 0<τ) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    ∃ A : FiniteMeasure X[2], A.mass=1 ∧
      ∀ hFin : ∀ n,ginibreFrameQuadraticTangentMeasure 1 (l n) (q n) (W n) univ<⊤,
      Tendsto (fun n ↦ crossoverQuadraticFramePathMeasure 1 (l n) (q n) (W n) (hFin n)) atTop (𝓝 A) := by
  have hFin (k n : ℕ) : ginibreFrameQuadraticTangentMeasure k (l n) (q n) (W n) univ<⊤ := by
    obtain ⟨C,hC,H⟩ := exists_ginibreFrameQuadraticTangentMeasure_univ_le (H:=(l n+1:ℝ)/W n) hδ hδ' k
    exact (H (hq n) (hBulk n) (hW n) le_rfl).trans_lt (lt_top_iff_ne_top.mpr hC)
  obtain ⟨A,_,hA⟩ := exists_limit_crossoverQuadraticFramePathMeasure
    q hq₀ hq₀' hδ hδ' hq hBulk hQL l hL W hW hτ hRatio 1
  have hm := NNReal.continuous_coe.continuousAt.tendsto.comp ((hA (hFin 1)).1.mass)
  have hOne := tendsto_crossoverRankTwoQuadraticMass_one q hq₀ hq₀' hδ hδ' hq hBulk hQL
    l hL W hW hτ hRatio (hFin 0) (hFin 1)
  have he : (A.mass:ℝ)=1 := tendsto_nhds_unique hm hOne
  exact ⟨A,by exact_mod_cast he,fun h ↦ (hA h).1⟩

end NHBandPoisson
