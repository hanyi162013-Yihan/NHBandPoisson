module

public import NHBandPoisson.CrossoverScalarCubicPinnedBridgePath

/-! The cubic term in the actual scalar action is the normalized
cubic statistic multiplied by the square root of the aspect ratio. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneReferenceCubicAction {l : ℕ} (q W t : ℝ) (x : Fin (l+1) → ℝ) : ℝ :=
  let y i := crossoverRankOneScalarReference q W x i+t
  W*(∑ i, crossoverScalarActionCubic q (y ((finRotate (l+1)).symm i)) (y i))

theorem crossoverRankOneReferenceCubicAction_eq_statistic {l : ℕ} (q : ℝ)
    {W : ℝ} (hW : 0<W) (t : ℝ) (x : Fin (l+1) → ℝ) :
    crossoverRankOneReferenceCubicAction q W t x =
      Real.sqrt (((l+1:ℕ):ℝ)/W)*crossoverScalarCubicStatistic (l+1) q x := by
  let L := l+1
  let e := (finRotate L).symm
  let w := crossoverScalarARWeight q L
  let f := crossoverFilteredInnovation e (Finset.range L) w x
  let u := Real.sqrt W
  let g (i : Fin L) := f i/u
  let Z := (∑ i, f i)/(L:ℝ)
  let d := t-Z/u
  have hY (i : Fin L) : crossoverRankOneScalarReference q W x i+t=g i+d := by
    change crossoverFilteredInnovation e (Finset.range L) (crossoverPinnedScalarFilter L w) x i/u+t=_
    rw [crossoverFilteredInnovation_pinned_eq]
    change (f i-Z)/u+t=f i/u+(t-Z/u)
    rw [sub_div]
    ring
  have hC (p x s : ℝ) : crossoverScalarActionCubic q (s*p) (s*x)=s^3*crossoverScalarActionCubic q p x := by
    simp only [crossoverScalarActionCubic_expand]
    ring
  unfold crossoverRankOneReferenceCubicAction crossoverScalarCubicStatistic
  simp_rw [hY]
  rw [sum_crossoverScalarActionCubic_add e]
  change W*(∑ i, crossoverScalarActionCubic q (f (e i)/u) (f i/u)) =
    Real.sqrt ((L:ℝ)/W)*((Real.sqrt (L:ℝ))⁻¹*(∑ i, crossoverScalarActionCubic q (f (e i)) (f i)))
  simp_rw [div_eq_inv_mul _ u,hC,← Finset.mul_sum]
  rw [Real.sqrt_div (Nat.cast_nonneg L)]
  have hu : 0<u := Real.sqrt_pos.mpr hW
  have hL : 0<Real.sqrt (L:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  have he : W=u^2 := (Real.sq_sqrt hW.le).symm
  field_simp [hu.ne',hL.ne']
  change (W * ∑ i, crossoverScalarActionCubic q (f (e i)) (f i))*u =
    u^3*(∑ i, crossoverScalarActionCubic q (f (e i)) (f i))
  rw [he]
  ring

set_option maxHeartbeats 1500000 in
theorem tendsto_crossoverRankOneReferenceCubicAction_pinnedPath_productLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q : ℕ → Icc (0:ℝ) (1-δ)) (q₀ : Icc (0:ℝ) (1-δ)) (hq : Tendsto q atTop (𝓝 q₀))
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0<W n) (hτ : 0≤τ)
    (hRatio : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let G := zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-(q₀:ℝ))))
    Tendsto (fun n ↦ (crossoverGaussianBlockProbability (l n+1)).map (fun x ↦
      (crossoverRankOneReferenceCubicAction (q n:ℝ) (W n) (crossoverRankOneWindingMean (l n+1) m) x,
        crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x+crossoverWindingPath m)))
      atTop (𝓝 ((G.map (fun x : ℝ ↦ Real.sqrt τ*x)).prod
        (B.map (fun f : P ↦ f+crossoverWindingPath m)))) := by
  intro G B
  let L n := l n+1
  let ν n := crossoverGaussianBlockProbability (L n)
  let d := crossoverWindingPath m
  let Q := B.map (fun f : P ↦ f+d)
  let c (n : ℕ) := Real.sqrt ((L n:ℝ)/W n)
  let F (n : ℕ) (x : Fin (L n) → ℝ) :=
    (crossoverScalarCubicStatistic (L n) (q n:ℝ) x,crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x+d)
  let T (p : ℝ × (ℝ × P)) : ℝ × P := (p.1*p.2.1,p.2.2)
  have hT : Continuous T := by unfold T; fun_prop
  have hF (n : ℕ) : Measurable (F n) :=
    ((continuous_crossoverScalarCubicStatistic _ _).prodMk
      ((continuous_crossoverRankOneScalarReferencePath _ _).add_const d)).measurable
  have hc : Tendsto c atTop (𝓝 (Real.sqrt τ)) := (Real.continuous_sqrt.tendsto _).comp hRatio
  have hWk : Tendsto (fun n ↦ (ν n).map (F n)) atTop (𝓝 (G.prod Q)) :=
    tendsto_crossoverScalarCubic_pinnedBridgePath_productLaw hδ hδ₁ q q₀ hq l hl W hW hτ hRatio m
  have h := (continuous_probabilityMeasure_map_of_joint_continuous hT).continuousAt.tendsto.comp (hc.prodMk_nhds hWk)
  have hQ : Q.map id=Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  have he : (G.prod Q).map (fun p ↦ T (Real.sqrt τ,p)) = (G.map (fun x : ℝ ↦ Real.sqrt τ*x)).prod Q := by
    change (G.prod Q).map (Prod.map (fun x : ℝ ↦ Real.sqrt τ*x) id)=_
    have hScale : Measurable (fun x : ℝ ↦ Real.sqrt τ*x) := measurable_const.mul measurable_id
    rw [← ProbabilityMeasure.map_prod_map _ _ hScale measurable_id,hQ]
  change Tendsto (fun n ↦ ((ν n).map (F n)).map (fun p ↦ T (c n,p)))
    atTop (𝓝 ((G.prod Q).map (fun p ↦ T (Real.sqrt τ,p)))) at h
  rw [he] at h
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  have hn : Measurable (fun p : ℝ × P ↦ T (c n,p)) :=
    (hT.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map hn (hF n)]
  congr 1
  funext x
  change (c n*(F n x).1,(F n x).2) = _
  rw [crossoverRankOneReferenceCubicAction_eq_statistic _ (hW n)]

end NHBandPoisson
