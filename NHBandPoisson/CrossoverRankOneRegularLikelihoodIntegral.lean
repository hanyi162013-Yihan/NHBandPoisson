module

public import NHBandPoisson.CrossoverRankOneRegularLikelihoodMoments
public import NHBandPoisson.CrossoverRankOneRegularLimitIntegral

/-! Weak convergence and the regular-chart square moment give
convergence of the actual likelihood integral at fixed winding. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneCutRegularTest {l : ℕ} (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) (φ : P × P → ℂ)
    (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : ℂ :=
  crossoverRankOneCutRegularLikelihood ρ k a m x*
    φ (crossoverRankOneReferencePathPair (‖a‖^2) ((k+1:ℕ):ℝ) m x)

theorem measurable_crossoverRankOneCutRegularTest {l : ℕ} (hL : 3≤l+1)
    (ρ : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) {φ : P × P → ℂ} (hφ : Measurable φ) :
    Measurable (crossoverRankOneCutRegularTest (l:=l) ρ k a m φ) :=
  (measurable_crossoverRankOneCutRegularLikelihood hL _ _ _ _).mul
    (hφ.comp (continuous_crossoverRankOneReferencePathPair _ _ _).measurable)

private theorem crossoverRankOneReferenceWindingCosts_le {L : ℕ} {W B : ℝ}
    (hL : 0<L) (hW : 0≤W) (hB : W/(L:ℝ)≤B) (m : ℤ) :
    let d := crossoverRankOneWindingMean L m
    W*(L:ℝ)*d^4+(L:ℝ)*d^2≤B*(2*Real.pi*(m:ℝ))^4+(2*Real.pi*(m:ℝ))^2 := by
  intro d
  let A := 2*Real.pi*(m:ℝ)
  let R := (L:ℝ)
  have hR : 0<R := Nat.cast_pos.mpr hL
  have hR₁ : 1≤R := Nat.one_le_cast.mpr (Nat.succ_le_of_lt hL)
  have hR₂ : 1≤R^2 := one_le_pow₀ hR₁
  change W*R*(A/R)^4+R*(A/R)^2≤B*A^4+A^2
  calc
    _ = (W/R)*A^4/R^2+A^2/R := by field_simp [hR.ne']
    _ ≤ (W/R)*A^4+A^2 := add_le_add
      (div_le_self (by positivity) hR₂) (div_le_self (sq_nonneg _) hR₁)
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hB (show 0≤A^4 by positivity)) (A^2)

/-- Weak likelihood limit with its determinant amplitude retained. -/
def CrossoverRankOneRegularLikelihoodLimit {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (τ : ℝ) (a : ℕ → ℂ) (a₀ : ℂ) (hA : δ≤1-‖a₀‖^2) (l k : ℕ → ℕ) (c : ℝ) : Prop :=
    let q₀ : Icc (0:ℝ) (1-δ) := ⟨‖a₀‖^2,sq_nonneg _,by linarith only [hA]⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod
        (crossoverRankOneInnovationLaw (l n))).map (crossoverRankOneRegularLikelihoodReadout (k n) (a n) m))
        atTop (𝓝 (((G.prod B).prod (G.prod Bm)).map (crossoverRankOneRegularLimitReadout z ((-1:ℂ)^m*(c:ℂ)))))

set_option maxHeartbeats 2900000 in
theorem exists_tendsto_integral_crossoverRankOneCutRegularTest_varying_withLikelihood
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧
      CrossoverRankOneRegularLikelihoodLimit hδ hδ₁ τ a a₀ hA l k c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r → ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      ∀ (φ : ℕ → P × P → ℂ) (ψ : P × P → ℂ),
      (∀ n, Measurable (φ n)) → Continuous ψ →
      (∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ {p : ℕ → P × P} {p₀ : P × P},
        Tendsto p atTop (𝓝 p₀) → Tendsto (fun n ↦ φ (σ n) (p n)) atTop (𝓝 (ψ p₀))) →
      ∀ {M : ℝ}, 0≤M → (∀ n p, ‖φ n p‖≤M) →
      Tendsto (fun n ↦ ∫ x, crossoverRankOneCutRegularTest (l:=l n) ρ (k n) (a n) m (φ n) x
        ∂((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n)) : Measure _))
        atTop (𝓝 ((Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*
          (∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*ψ p ∂(B.prod Bm : Measure _)))) := by
  intro B z
  let A := τ+1
  have hA₀ : 0<A := by unfold A; positivity
  obtain ⟨r,C,K,hr,hC,hK,N,hM⟩ := exists_integral_norm_pow_crossoverRankOneCutRegularLikelihood_le
    hδ hδ₁ hA₀ (p:=2) (by decide)
  obtain ⟨c,hc,hLaw⟩ := exists_tendsto_crossoverRankOneRegularLikelihood_jointLaw hδ hδ₁ hτ
    a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine ⟨r,c,hr,hc,hLaw,?_⟩
  intro ρ hρ hCut m Bm φ ψ hφ hψ hSeq M hM₀ hφM
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let Ω n := (Fin (l n+1) → ℝ) × (Fin (l n+1) → ℝ)
  let U n := crossoverRankOneRegularLikelihoodReadout (l:=l n) (k n) (a n) m
  let F (n : ℕ) := crossoverRankOneRegularWeightedReadout (φ n)
  let F₀ := crossoverRankOneRegularWeightedReadout ψ
  let X (n : ℕ) : Ω n → ℂ := F n ∘ U n
  let Y (n : ℕ) : Ω n → ℂ := crossoverRankOneCutRegularTest ρ (k n) (a n) m (φ n)
  let q₀ : Icc (0:ℝ) (1-δ) := ⟨‖a₀‖^2,sq_nonneg _,by linarith only [hA]⟩
  let v := crossoverScalarCubicVariance hδ hδ₁ q₀
  let G := (zeroMeanGaussianLaw v).map (fun z : ℝ ↦ Real.sqrt τ*z)
  let d := (-1:ℂ)^m*(c:ℂ)
  let D := (G.prod B).prod (G.prod Bm)
  let Z := crossoverRankOneRegularLimitReadout z d
  have hF₀ : Continuous F₀ := continuous_crossoverRankOneRegularWeightedReadout hψ
  have hF (n : ℕ) : Measurable (F n) := by
    unfold F crossoverRankOneRegularWeightedReadout
    exact (((Complex.continuous_exp.measurable.comp measurable_fst).mul measurable_snd.fst).mul
      measurable_snd.snd.fst).mul ((hφ n).comp measurable_snd.snd.snd)
  have hZ : Continuous Z := by
    have hPath : Continuous (fun x : (ℝ × P) × (ℝ × P) ↦ (x.1.2,x.2.2)) :=
      continuous_fst.snd.prodMk continuous_snd.snd
    have hLog : Continuous (fun x : (ℝ × P) × (ℝ × P) ↦
        -(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ)) := by fun_prop
    exact hLog.prodMk (continuous_const.prodMk
      (((continuous_crossoverSpatialOverlapReadout _).comp hPath).prodMk hPath))
  have hU (n : ℕ) : Measurable (U n) := measurable_crossoverRankOneRegularLikelihoodReadout (hLen n) _ _ _
  have hX (n : ℕ) : Measurable (X n) := (hF n).comp (hU n)
  have hY (n : ℕ) : Measurable (Y n) :=
    measurable_crossoverRankOneCutRegularTest (hLen n) _ _ _ _ (hφ n)
  have hLawX : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 (D.map (F₀ ∘ Z))) := by
    have h := tendsto_probabilityMeasure_map_of_varying_readout (hLaw m) F hF F₀ hF₀ (by
      intro σ hσ u u₀ h
      have hP := (continuous_snd.snd.snd.tendsto _).comp h
      have h₀ := ((Complex.continuous_exp.comp continuous_fst).tendsto _).comp h
      have h₁ := (continuous_snd.fst.tendsto _).comp h
      have h₂ := (continuous_snd.snd.fst.tendsto _).comp h
      exact ((h₀.mul h₁).mul h₂).mul (hSeq σ hσ hP))
    have he : (D.map Z).map F₀=D.map (F₀ ∘ Z) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact Measure.map_map hF₀.measurable hZ.measurable
    change Tendsto (fun n ↦ ((ν n).map (U n)).map (F n)) atTop (𝓝 ((D.map Z).map F₀)) at h
    rw [he] at h
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (hF n) (hU n)
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n : Measure (Ω n)).real {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_measureReal_crossoverRankOneRegularChartReference_compl hδ hδ₁ hρ a
        (Eventually.of_forall hBulk) l k hl hk hAspect m)
    filter_upwards with n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx hy
    have h : Y n x=X n x := by
      unfold Y X crossoverRankOneCutRegularTest crossoverRankOneCutRegularLikelihood
        crossoverRankOneCutScalarLikelihood crossoverRankOneCutDeterminantNormal
      rw [indicator_of_mem hy,indicator_of_mem hy]
      unfold Function.comp F U crossoverRankOneRegularWeightedReadout crossoverRankOneRegularLikelihoodReadout
      dsimp only
      ring
    change ε<dist (Y n x) (X n x) at hx
    rw [h,dist_self] at hx
    exact (not_lt_of_ge hε.le) hx
  have hLawY := tendsto_probabilityMeasure_map_of_coupling_tail ν hX hY hLawX hTail
  let B₀ := (2/τ)*(2*Real.pi*(m:ℝ))^4+(2*Real.pi*(m:ℝ))^2
  let K₀ := M^2*(K*Real.exp (C*(A+B₀)))
  have hM' : ∀ᶠ n in atTop, Integrable (fun u : ℂ ↦ ‖u‖^2) ((ν n).map (Y n) : Measure ℂ) ∧
      (∫ u : ℂ, ‖u‖^2 ∂((ν n).map (Y n) : Measure ℂ))≤K₀ := by
    filter_upwards [(tendsto_atTop.1 hk) N,hAspect.eventually_le_const (lt_add_one τ),
      hAspect.eventually_const_lt (half_lt_self hτ)] with n hn hRatio hRatio'
    let W := ((k n+1:ℕ):ℝ)
    let L := ((l n+1:ℕ):ℝ)
    let t := crossoverRankOneWindingMean (l n+1) m
    let V := crossoverRankOneCutRegularLikelihood (l:=l n) ρ (k n) (a n) m
    let μ := (ν n : Measure (Ω n))
    have hW : 0<W := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hL : 0<L := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hQ : W/L≤2/τ := by
      have h := (lt_div_iff₀ hW).mp hRatio'
      apply (div_le_div_iff₀ hL hτ).mpr
      linarith only [h]
    have hcst : W*L*t^4+L*t^2≤B₀ :=
      crossoverRankOneReferenceWindingCosts_le (Nat.succ_pos (l n)) hW.le hQ m
    obtain ⟨hI,hB⟩ := hM (k n) hn (l n) (hLen n) hRatio (a n) (hBulk n) m hρ hCut
    have hS : Continuous (fun u : ℂ ↦ ‖u‖^2) := continuous_norm.pow 2
    have hFdom (x : Ω n) : ‖Y n x‖^2≤M^2*‖V x‖^2 := by
      change ‖V x*φ n (crossoverRankOneReferencePathPair _ _ _ x)‖^2≤_
      rw [norm_mul,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hφM n _) _) (sq_nonneg _)
    have hDom : Integrable (fun x : Ω n ↦ M^2*‖V x‖^2) μ := hI.const_mul _
    have hYI : Integrable (fun x : Ω n ↦ ‖Y n x‖^2) μ := hDom.mono'
      (hS.measurable.comp (hY n)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFdom x)
    refine ⟨?_,?_⟩
    · rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hS.aestronglyMeasurable (hY n).aemeasurable]
      exact hYI
    · rw [ProbabilityMeasure.toMeasure_map,integral_map (hY n).aemeasurable hS.aestronglyMeasurable]
      refine (integral_mono hYI hDom hFdom).trans ?_
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine hB.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le)
      apply mul_le_mul_of_nonneg_left _ hC.le
      change L/W+W*L*t^4+L*t^2≤A+B₀
      linarith only [hRatio,hcst]
  obtain ⟨_,hInt⟩ := integrable_and_tendsto_integral_id_complex_of_weak_square_bound hLawY hM'
  have hG : (G : Measure ℝ)=gaussianReal 0 (⟨(Real.sqrt τ)^2,sq_nonneg _⟩*v) := by
    unfold G
    rw [ProbabilityMeasure.toMeasure_map]
    change (gaussianReal 0 v).map (fun z : ℝ ↦ Real.sqrt τ*z)=_
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  have hDV : (∫ u : ℂ, u ∂(D.map (F₀ ∘ Z) : Measure ℂ))=
      (Complex.exp (z:ℂ)*d)*(∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*ψ p
        ∂(B.prod Bm : Measure _)) := by
    have hMap : (∫ u : ℂ, u ∂(D.map (F₀ ∘ Z) : Measure ℂ))=
        ∫ u, (F₀ ∘ Z) u ∂(D : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (hF₀.comp hZ).measurable.aemeasurable continuous_id.aestronglyMeasurable
    rw [hMap]
    have hD : (D : Measure ((ℝ × P) × (ℝ × P))) =
        ((G : Measure ℝ).prod (B : Measure P)).prod ((G : Measure ℝ).prod (Bm : Measure P)) := rfl
    rw [hD,hG]
    exact integral_crossoverRankOneRegularWeightedReadout_limit B Bm _ z d ψ hψ
  rw [hDV] at hInt
  refine hInt.congr fun n ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (hY n).aemeasurable continuous_id.aestronglyMeasurable

theorem exists_tendsto_integral_crossoverRankOneCutRegularTest_varying
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r → ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      ∀ (φ : ℕ → P × P → ℂ) (ψ : P × P → ℂ),
      (∀ n, Measurable (φ n)) → Continuous ψ →
      (∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ {p : ℕ → P × P} {p₀ : P × P},
        Tendsto p atTop (𝓝 p₀) → Tendsto (fun n ↦ φ (σ n) (p n)) atTop (𝓝 (ψ p₀))) →
      ∀ {M : ℝ}, 0≤M → (∀ n p, ‖φ n p‖≤M) →
      Tendsto (fun n ↦ ∫ x, crossoverRankOneCutRegularTest (l:=l n) ρ (k n) (a n) m (φ n) x
        ∂((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n)) : Measure _))
        atTop (𝓝 ((Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*
          (∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*ψ p ∂(B.prod Bm : Measure _)))) := by
  obtain ⟨r,c,hr,hc,_,H⟩ := exists_tendsto_integral_crossoverRankOneCutRegularTest_varying_withLikelihood
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  exact ⟨r,c,hr,hc,H⟩

set_option maxHeartbeats 2900000 in
theorem exists_tendsto_integral_crossoverRankOneCutRegularTest
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ r c : ℝ, 0<r ∧ 0<c ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r → ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      ∀ (φ : P × P → ℂ), Continuous φ → ∀ {M : ℝ}, 0≤M → (∀ p, ‖φ p‖≤M) →
      Tendsto (fun n ↦ ∫ x, crossoverRankOneCutRegularTest (l:=l n) ρ (k n) (a n) m φ x
        ∂((crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n)) : Measure _))
        atTop (𝓝 ((Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*
          (∫ p : P × P, crossoverSpatialOverlapReadout unitIntervalPathMean p*φ p ∂(B.prod Bm : Measure _)))) := by
  intro B z
  obtain ⟨r,c,hr,hc,H⟩ := exists_tendsto_integral_crossoverRankOneCutRegularTest_varying
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  refine ⟨r,c,hr,hc,?_⟩
  intro ρ hρ hCut m Bm φ hφ M hM hBd
  exact H hρ hCut m (fun _ ↦ φ) φ (fun _ ↦ hφ.measurable) hφ
    (fun _ _ _ _ h ↦ (hφ.tendsto _).comp h) hM (fun _ ↦ hBd)

end NHBandPoisson
