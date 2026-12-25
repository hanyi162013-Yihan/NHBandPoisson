module

public import NHBandPoisson.GaussianTraceComparison

/-! Shared Gaussian noise and extension by zero realize the
weighted trace comparison for a box and its principal interval. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem pinnedVectorsTraceWeight_extend_interval_eq
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x y : Site W r, R (e x).1 (e y).1 ↔ OpenAdjacent x.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (z : ℂ) (l u : BandVector W r) (k : ℕ) :
    pinnedVectorsTraceWeight R z (e a) (extendBandVector e l) (extendBandVector e u) k =
      pinnedVectorsTraceWeight OpenAdjacent z a l u k := by
  let F (j : AdjacentRowColumns R (e a)) := extendBandVector e u j.val
  let f := intervalRowColumnsEquiv R e a (hAdj a) hNoCut
  have hF : F ∘ f = fun j : AdjacentRowColumns OpenAdjacent a ↦ u j.val := by
    funext j
    change extendBandVector e u (f j).val=u j.val
    rw [show (f j).val=e j.val from intervalRowColumnsEquiv_val R e a (hAdj a) hNoCut j,
      extendBandVector_apply_embedding]
  unfold pinnedVectorsTraceWeight
  rw [trace_normalizedPinnedOuterProduct_extend R OpenAdjacent e hAdj l u]
  have hExp : gaussianRowExpFactor W z F=gaussianRowExpFactor W z
      (fun j : AdjacentRowColumns OpenAdjacent a ↦ u j.val) := by
    rw [← gaussianRowExpFactor_reindex W z f F,hF]
  exact congrArg (fun x ↦ x*(3*(W:ℝ)*‖(normalizedPinnedOuterProduct OpenAdjacent l u).trace‖^2)^k) hExp

set_option maxHeartbeats 750000 in
theorem lintegral_gaussianPinnedTraceWeight_interval_sub_le_of_moments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) (ν : Measure (BandMatrix W r)) [IsProbabilityMeasure μ]
    (hW : 0<W) (e : Site W r ↪ Site W ℓ) (a : Site W r)
    (hAdj : ∀ x y : Site W r, R (e x).1 (e y).1 ↔ OpenAdjacent x.1 y.1)
    (hNoCut : ∀ v : RestrictionExterior e, ¬R (e a).1 v.val.1)
    (hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e) μ ν)
    (hCard : Fintype.card (AdjacentRowColumns R (e a))≤4*W)
    (z : ℂ) (hz : ‖z‖≤1) (k : ℕ) (hk : 1≤k) (hk' : k≤2)
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (P t K : ℝ) (hP : 1≤P) (ht : 0≤t) (hK : 1≤K)
    (d : Site W ℓ → ℕ) (d' : Site W r → ℕ) (D : ℕ)
    (hDist : ∀ y, d (e y)≤d' y) (hExt : ∀ x∉Set.range e, D≤d x)
    (hSum : (∑ i, Real.exp (-(t/8)*(d i : ℝ)))≤K) :
    let ρ := gaussianPinnedSampleLaw R (e a) μ
    let ρ' := gaussianPinnedSampleLaw OpenAdjacent a ν
    let f := gaussianPinnedSampleRestrict R e a (hAdj a) hNoCut
    let L := gaussianPinnedSampleLeft R z (e a)
    let U := gaussianPinnedSampleRight R z (e a)
    let L' := gaussianPinnedSampleLeft OpenAdjacent z a
    let U' := gaussianPinnedSampleRight OpenAdjacent z a
    (∀ x, (∫⁻ p, scalarSquarePower q (L p x) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-t*d x)) ∧
      (∫⁻ p, scalarSquarePower q (U p x) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-t*d x))) →
    (∀ y, (∫⁻ p, scalarSquarePower q (L' p y) ∂ρ')≤ENNReal.ofReal (P*Real.exp (-t*d' y)) ∧
      (∫⁻ p, scalarSquarePower q (U' p y) ∂ρ')≤ENNReal.ofReal (P*Real.exp (-t*d' y))) →
    (∀ y, (∫⁻ p, scalarSquarePower q (L p (e y)-L' (f p) y) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-(t*D))) ∧
      (∫⁻ p, scalarSquarePower q (U p (e y)-U' (f p) y) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-(t*D)))) →
    (∫⁻ p, ENNReal.ofReal |gaussianPinnedTraceWeight R p.1 z (e a) p.2 k-
      gaussianPinnedTraceWeight OpenAdjacent (f p).1 z a (f p).2 k| ∂ρ)≤
      ENNReal.ofReal ((3*(W:ℝ))^k*(144*(W:ℝ)^3*P+512*P^4*K^4)*(P*K^8)*Real.exp (-(t*D)/16)) := by
  dsimp only
  intro hFull hSub hNear
  let ρ := gaussianPinnedSampleLaw R (e a) μ
  let ρ' := gaussianPinnedSampleLaw OpenAdjacent a ν
  let f := gaussianPinnedSampleRestrict R e a (hAdj a) hNoCut
  let L := gaussianPinnedSampleLeft R z (e a)
  let U := gaussianPinnedSampleRight R z (e a)
  let L' := gaussianPinnedSampleLeft OpenAdjacent z a
  let U' := gaussianPinnedSampleRight OpenAdjacent z a
  let L₀ (x : GaussianPinnedSample R (e a)) := extendBandVector e (L' (f x))
  let U₀ (x : GaussianPinnedSample R (e a)) := extendBandVector e (U' (f x))
  have hF : MeasurePreserving f ρ ρ' :=
    measurePreserving_gaussianPinnedSampleRestrict R μ ν e a (hAdj a) hNoCut hMap
  have hL i : Measurable (fun x ↦ L x i) := measurable_gaussianPinnedSampleLeft_apply R z (e a) i
  have hU i : Measurable (fun x ↦ U x i) := measurable_gaussianPinnedSampleRight_apply R z (e a) i
  have hL' i : Measurable (fun x ↦ L' x i) := measurable_gaussianPinnedSampleLeft_apply OpenAdjacent z a i
  have hU' i : Measurable (fun x ↦ U' x i) := measurable_gaussianPinnedSampleRight_apply OpenAdjacent z a i
  have hL₀ (i : Site W ℓ) : Measurable (fun x ↦ L₀ x i) := measurable_extendBandVector_apply e (L' ∘ f)
    (fun j ↦ (hL' j).comp hF.measurable) i
  have hU₀ (i : Site W ℓ) : Measurable (fun x ↦ U₀ x i) := measurable_extendBandVector_apply e (U' ∘ f)
    (fun j ↦ (hU' j).comp hF.measurable) i
  have hLp (x : GaussianPinnedSample R (e a)) : L x (e a)=1 := gaussianPinnedSampleLeft_at_pin R z (e a) x
  have hUp (x : GaussianPinnedSample R (e a)) : U x (e a)=1 := gaussianPinnedSampleRight_at_pin R z (e a) x
  have hLp₀ (x : GaussianPinnedSample R (e a)) : L₀ x (e a)=1 := by simp [L₀,L']
  have hUp₀ (x : GaussianPinnedSample R (e a)) : U₀ x (e a)=1 := by simp [U₀,U']
  have hML (i : Site W ℓ) :=
    lintegral_extendBandVector_and_sub_le ρ ρ' L L' f hF e hL' d d' D hDist hExt hq (zero_le_one.trans hP) ht
      (fun x ↦ (hFull x).1) (fun y ↦ (hSub y).1) (fun y ↦ by simpa only [neg_mul] using (hNear y).1) i
  have hMU (i : Site W ℓ) :=
    lintegral_extendBandVector_and_sub_le ρ ρ' U U' f hF e hU' d d' D hDist hExt hq (zero_le_one.trans hP) ht
      (fun x ↦ (hFull x).2) (fun y ↦ (hSub y).2) (fun y ↦ by simpa only [neg_mul] using (hNear y).2) i
  have hDL (i : Site W ℓ) : (∫⁻ p, scalarSquarePower q (L p i-L₀ p i) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-(t*D))) := by
    simpa only [neg_mul] using (hML i).2
  have hDU (i : Site W ℓ) : (∫⁻ p, scalarSquarePower q (U p i-U₀ p i) ∂ρ)≤ENNReal.ofReal (P*Real.exp (-(t*D))) := by
    simpa only [neg_mul] using (hMU i).2
  have h := lintegral_pinnedVectorsTraceWeight_sub_le ρ R hW z hz k hk hk' L U L₀ U₀ (e a)
    ((hAdj a a).mpr (Or.inl rfl)) hLp hUp hLp₀ hUp₀ hL hU hL₀ hU₀ hCard hq hq'
    P (t*D) t K hP (by positivity) ht hK d hSum
      (fun i ↦ (hFull i).1) (fun i ↦ (hFull i).2) (fun i ↦ (hML i).1) (fun i ↦ (hMU i).1) hDL hDU
  have h₀ (p : GaussianPinnedSample R (e a)) :
      pinnedVectorsTraceWeight R z (e a) (L p) (U p) k=gaussianPinnedTraceWeight R p.1 z (e a) p.2 k :=
    pinnedVectorsTraceWeight_eq_gaussianPinnedTraceWeight R z (e a) p k
  have h₁ (p : GaussianPinnedSample R (e a)) :
      pinnedVectorsTraceWeight R z (e a) (L₀ p) (U₀ p) k=gaussianPinnedTraceWeight OpenAdjacent (f p).1 z a (f p).2 k :=
    (pinnedVectorsTraceWeight_extend_interval_eq R e a hAdj hNoCut z (L' (f p)) (U' (f p)) k).trans
      (pinnedVectorsTraceWeight_eq_gaussianPinnedTraceWeight OpenAdjacent z a (f p) k)
  simpa only [h₀,h₁] using h

end NHBandPoisson
