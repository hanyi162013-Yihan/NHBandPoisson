module

public import NHBandPoisson.CrossoverArcPhysicalWindingMoment
public import NHBandPoisson.CrossoverArcRankOneCausalMoment

/-! Evaluation of the signed physical background-companion moment. Pairing
the independent real and imaginary cubic scores leaves the original
Brownian short-arc response and a common positive normalization. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ProbabilityTheory NNReal ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "I" => (ℝ×P)×(ℝ×P)

theorem integral_crossoverArcGaussianScores_mul_pathTest
    (B₁ B₂ : ProbabilityMeasure P) (v : ℝ≥0) (z : ℝ) (t : ℂ) (F : P×P→ℂ) (hF : Continuous F) :
    let G := gaussianReal 0 v
    (∫ x : I,(Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*t)*F (x.1.2,x.2.2)
      ∂(G.prod (B₁ : Measure P)).prod (G.prod (B₂ : Measure P))) =
      (Complex.exp (z:ℂ)*t)*(∫ x,F x ∂(B₁ : Measure P).prod (B₂ : Measure P)) := by
  intro G
  let T (x : I) := ((x.1.1,x.2.1),x.1.2,x.2.2)
  let R (x : ℝ×ℝ) := Complex.exp (-(x.1:ℂ)+Complex.I*(x.2:ℂ))
  let K (u : (ℝ×ℝ)×(P×P)) := R u.1*F u.2
  have hR : Continuous R := by unfold R; fun_prop
  have hK : Continuous K := hR.fst'.mul hF.snd'
  let α := (B₁ : Measure P)
  let β := (B₂ : Measure P)
  have h : MeasurePreserving T ((G.prod α).prod (G.prod β)) ((G.prod G).prod (α.prod β)) := by
    have h₀ := measurePreserving_prodAssoc G α (G.prod β)
    have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc α G β)
    have h₂ := (Measure.measurePreserving_swap (μ:=α) (ν:=G)).prod (MeasurePreserving.id β)
    have h₃ := measurePreserving_prodAssoc G α β
    have h₄ := MeasurePreserving.symm _ (measurePreserving_prodAssoc G G (α.prod β))
    exact h₄.comp (((MeasurePreserving.id G).prod (h₃.comp (h₂.comp h₁))).comp h₀)
  have he (x : I) : (Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*t)*F (x.1.2,x.2.2)=
      (Complex.exp (z:ℂ)*t)*K (T x) := by
    unfold K R T
    dsimp only
    rw [Complex.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul,← integral_map h.measurable.aemeasurable hK.aestronglyMeasurable,h.map_eq]
  change _*(∫ u, R u.1*F u.2 ∂(G.prod G).prod (α.prod β))=_
  rw [integral_prod_mul,integral_crossoverCubicGaussian_exponential,one_mul]

theorem exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc_allMarks_withIntensity
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      Tendsto (fun n ↦ crossoverArcCenterIntensityRatio (l n) (k n)) atTop (𝓝 (c)) ∧
      ∀ (w : ℂ) {d : ℝ} (_hd : 0≤d) (_hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B₀ : ℝ} (hB : 0≤B₀) (ha : ∀ n i,‖a n i‖≤B₀),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*crossoverArcPhysicalCompanionWindingMoment ρ (k n) w d (a n)) atTop
            (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  intro S
  let q : Icc (0:ℝ) (1-1) := ⟨0,by norm_num,by norm_num⟩
  let v := crossoverScalarCubicVariance zero_lt_one le_rfl q
  let G := (zeroMeanGaussianLaw v).map (fun x : ℝ ↦ Real.sqrt τ*x)
  let B := crossoverBrownianBridgePathLaw (S:ℝ)
  let Bm (m : ℤ) := B.map (fun f : P ↦ f+crossoverWindingPath m)
  let z := crossoverReferenceLowerAngularLimit 0 τ
  obtain ⟨c,hc,hMass,H₀⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_allMarks_withIntensity hτ l k hl hk hLen hRatio
  let C := Real.exp z*c
  refine ⟨C,mul_pos (Real.exp_pos _) hc,hMass,?_⟩
  intro w d hd hd₁ a B₀ hB ha
  let t := crossoverArcCenterCoupling τ w
  let F (p : P×P) := crossoverArcPathResponse t.1 t.2 d (crossoverArcLogAngleFields p)
  let r := (Real.sqrt (S:ℝ):ℂ)*w
  let s := (Real.sqrt (S:ℝ):ℂ)*conj w
  let E := Complex.exp ((d*‖w‖^2:ℝ):ℂ)
  let D (m : ℤ) := (G.prod B).prod (G.prod (Bm m))
  have hF : Continuous F := (continuous_crossoverArcPathResponse_center hτ w d).comp continuous_crossoverArcLogAngleFields
  have hG : (G : Measure ℝ)=gaussianReal 0 (⟨(Real.sqrt τ)^2,sq_nonneg _⟩*v) := by
    unfold G
    rw [ProbabilityMeasure.toMeasure_map]
    change (gaussianReal 0 v).map (fun x : ℝ ↦ Real.sqrt τ*x)=_
    rw [gaussianReal_map_const_mul,mul_zero]
    rfl
  obtain ⟨R,hR,H⟩ := H₀ w d a hB ha
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  let L (m : ℤ) := ∫ x : I,(Complex.exp (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ))*((-1:ℂ)^m*(c:ℂ)))*F (x.1.2,x.2.2) ∂(D m : Measure I)
  let A (m : ℤ) := ∫ p : P×P,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(S:ℂ))*
      crossoverArcBridgeResponse r s d m p) ∂(B : Measure P).prod (B : Measure P)
  have hL m : L m=(Complex.exp (z:ℂ)*((-1:ℂ)^m*(c:ℂ)))*(∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P)) := by
    unfold L
    rw [show (D m : Measure I)=((G : Measure ℝ).prod (B : Measure P)).prod ((G : Measure ℝ).prod (Bm m : Measure P)) from rfl,hG]
    exact integral_crossoverArcGaussianScores_mul_pathTest B (Bm m) _ z _ F hF
  have hBridge m : (∫ p,F p ∂(B : Measure P).prod (Bm m : Measure P))=
      ∫ p,crossoverArcBridgeResponse r s d m p ∂(B : Measure P).prod (B : Measure P) := by
    let u (f : P) := f+crossoverWindingPath m
    have hu : Continuous u := continuous_id.add_const _
    have he : (B : Measure P).prod (Bm m : Measure P)=
        ((B : Measure P).prod (B : Measure P)).map (Prod.map id u) := by
      change (B : Measure P).prod ((B : Measure P).map u)=_
      exact (by simpa using Measure.map_prod_map (B : Measure P) (B : Measure P) measurable_id hu.measurable)
    rw [he,integral_map (measurable_id.prodMap hu.measurable).aemeasurable hF.aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun p ↦ ?_
    rw [← crossoverArcPathResponse_logBridge]
    exact crossoverArcPathResponse_centerCoupling_eq_balanced_allMarks hτ w d _
  have hTerm (m : ℤ) : (crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*L m=(C:ℂ)*A m := by
    rw [hL,hBridge]
    unfold A C
    rw [integral_const_mul,integral_const_mul,crossoverArcGaussianWindingWeight_ofReal,Complex.ofReal_mul,Complex.ofReal_exp]
    ring
  have h := (H ρ hρ).const_mul E
  change Tendsto _ atTop (𝓝 (E*∑' m : ℤ,(crossoverGaussianWindingWeight (S:ℝ) m:ℂ)*L m)) at h
  simp_rw [hTerm,tsum_mul_left] at h
  rw [mul_left_comm E] at h
  have hCausal : E*(∑' m : ℤ,A m)=crossoverArcRankOneCausalSecondMoment S d w := rfl
  rw [hCausal,crossoverArcRankOneCausalSecondMoment_eq_shortArcSeries (show 0<S by change 0<3*τ/2; positivity) hd hd₁ w] at h
  exact h

theorem exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc_allMarks
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ)) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c : ℝ, 0<c ∧
      ∀ {w : ℂ} (_hw : w≠0) {d : ℝ} (_hd : 0≤d) (_hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B₀ : ℝ} (hB : 0≤B₀) (ha : ∀ n i,‖a n i‖≤B₀),
        ∃ r : ℝ, 0<r ∧ ∀ ρ∈Ioc 0 r,
          Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*crossoverArcPhysicalCompanionWindingMoment ρ (k n) w d (a n)) atTop
            (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,_,H⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc_allMarks_withIntensity hτ l k hl hk hLen hRatio
  exact ⟨c,hc,fun {w} _ ↦ H w⟩

theorem exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    {w : ℂ} (hw : w≠0) {d : ℝ} (hd : 0≤d) (hd₁ : d≤1)
    (a : ∀ n,Fin (l n+1)→ℂ) {B₀ : ℝ} (hB : 0≤B₀) (ha : ∀ n i,‖a n i‖≤B₀) :
    let S : ℝ≥0 := ⟨3*τ/2,by positivity⟩
    ∃ c r : ℝ, 0<c ∧ 0<r ∧ ∀ ρ∈Ioc 0 r,
      Tendsto (fun n ↦ Complex.exp ((d*‖w‖^2:ℝ):ℂ)*crossoverArcPhysicalCompanionWindingMoment ρ (k n) w d (a n)) atTop
        (𝓝 ((c:ℂ)*(crossoverArcShortArcSecondMoment (crossoverArcCircleHeatValue S⁻¹) S d (‖w‖^2):ℂ))) := by
  obtain ⟨c,hc,H⟩ := exists_tendsto_crossoverArcPhysicalCompanionWindingMoment_shortArc_allMarks hτ l k hl hk hLen hRatio
  obtain ⟨r,hr,HR⟩ := H hw hd hd₁ a hB ha
  exact ⟨c,r,hc,hr,HR⟩

end NHBandPoisson
