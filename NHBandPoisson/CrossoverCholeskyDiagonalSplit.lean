module

public import NHBandPoisson.CrossoverCholeskyDiagonalIntervalRescaling

/-! Two disjoint rebased segments of a diagonal log driver have the
product law of the two shorter-time diagonal drivers. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem crossoverCholeskyDiagonalFreePathLaw_disjoint_affine_restriction {T : ℝ} (hT : 0≤T)
    (v : ℝ) (a b c d : unitInterval) (hab : a≤b) (hcd : c≤d) (hbc : b≤c) :
    let A := crossoverRebasedIntervalPath a (crossoverAffineTime a b hab)
    let B := crossoverRebasedIntervalPath c (crossoverAffineTime c d hcd)
    (crossoverCholeskyDiagonalFreePathLaw T v).map (fun f : P ↦ (A f,B f)) =
      (crossoverCholeskyDiagonalFreePathLaw (T*((b:ℝ)-(a:ℝ))) v).prod
        (crossoverCholeskyDiagonalFreePathLaw (T*((d:ℝ)-(c:ℝ))) v) := by
  intro A B
  let φ := crossoverAffineTime a b hab
  let ψ := crossoverAffineTime c d hcd
  let δ₁ := (b:ℝ)-(a:ℝ)
  let δ₂ := (d:ℝ)-(c:ℝ)
  let μ := (crossoverBrownianFreeDriverLaw T:Measure P)
  let F (s : ℝ) (f : P) := (1/2:ℝ) • f+(s*v) • unitIntervalTime
  let R (f : P) := (A f,B f)
  let L := Prod.map (F (T*δ₁)) (F (T*δ₂))
  have hF (s : ℝ) : Measurable (F s) := by unfold F; fun_prop
  have hR : Measurable R := (A.continuous.prodMk B.continuous).measurable
  have hL : Measurable L := (hF _).prodMap (hF _)
  have hφ (t : unitInterval) : a≤φ t ∧ φ t≤c := by
    have h₀ := monotone_crossoverAffineTime a b hab (show (0:unitInterval)≤t from t.2.1)
    have h₁ := monotone_crossoverAffineTime a b hab (show t≤(1:unitInterval) from t.2.2)
    exact ⟨by simpa only [φ,crossoverAffineTime_zero] using h₀,
      (show φ t≤b by simpa only [φ,crossoverAffineTime_one] using h₁).trans hbc⟩
  have hψ (t : unitInterval) : c≤ψ t := by
    have h := monotone_crossoverAffineTime c d hcd (show (0:unitInterval)≤t from t.2.1)
    simpa only [ψ,crossoverAffineTime_zero] using h
  have hI : IndepFun A B μ := indepFun_crossoverBrownianFreeDriverLaw_disjoint_paths hT a c φ ψ hφ hψ
  have hEq : R ∘ F T=L ∘ R := by
    funext f
    apply Prod.ext <;> apply ContinuousMap.ext <;> intro t
    · change (1/2:ℝ)*f (φ t)+(T*v)*(φ t:ℝ)-((1/2:ℝ)*f a+(T*v)*(a:ℝ))=
        (1/2:ℝ)*(f (φ t)-f a)+(T*δ₁*v)*(t:ℝ)
      change _+(T*v)*(δ₁*(t:ℝ)+(a:ℝ))-_=_
      ring
    · change (1/2:ℝ)*f (ψ t)+(T*v)*(ψ t:ℝ)-((1/2:ℝ)*f c+(T*v)*(c:ℝ))=
        (1/2:ℝ)*(f (ψ t)-f c)+(T*δ₂*v)*(t:ℝ)
      change _+(T*v)*(δ₂*(t:ℝ)+(c:ℝ))-_=_
      ring
  have hμ₁ : μ.map A=(crossoverBrownianFreeDriverLaw (T*δ₁):Measure P) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun r : ProbabilityMeasure P ↦ (r:Measure P))
        (crossoverBrownianFreeDriverLaw_affine_restriction hT a b hab)
  have hμ₂ : μ.map B=(crossoverBrownianFreeDriverLaw (T*δ₂):Measure P) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      congrArg (fun r : ProbabilityMeasure P ↦ (r:Measure P))
        (crossoverBrownianFreeDriverLaw_affine_restriction hT c d hcd)
  have hm : μ.map R=(μ.map A).prod (μ.map B) :=
    hI.map_prod_eq_prod_map_map A.continuous.measurable.aemeasurable B.continuous.measurable.aemeasurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverCholeskyDiagonalFreePathLaw,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]
  change (μ.map (F T)).map R=((crossoverBrownianFreeDriverLaw (T*δ₁):Measure P).map (F (T*δ₁))).prod
    ((crossoverBrownianFreeDriverLaw (T*δ₂):Measure P).map (F (T*δ₂)))
  rw [Measure.map_map hR (hF T),hEq,← Measure.map_map hL hR,hm,hμ₁,hμ₂,
    Measure.map_prod_map _ _ (hF _) (hF _)]

end NHBandPoisson
