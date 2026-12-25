module

public import NHBandPoisson.CrossoverRankOneScalarLogApproximation
public import NHBandPoisson.CrossoverScalarCubicPairedPathLimit

/-! Joint regular-chart convergence of the scalar likelihood,
determinant ratio, normal factor, and continuous profile paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverRankOneReferencePathPair {l : ℕ} (q W : ℝ) (m : ℤ)
    (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : P × P :=
  (crossoverRankOneScalarReferencePath q W x.1,
    crossoverRankOneScalarReferencePath q W x.2+crossoverWindingPath m)

theorem continuous_crossoverRankOneReferencePathPair {l : ℕ} (q W : ℝ) (m : ℤ) :
    Continuous (crossoverRankOneReferencePathPair (l:=l) q W m) :=
  ((continuous_crossoverRankOneScalarReferencePath q W).comp continuous_fst).prodMk
    (((continuous_crossoverRankOneScalarReferencePath q W).comp continuous_snd).add_const _)

def crossoverRankOneRegularLikelihoodReadout {l : ℕ} (k : ℕ) (a : ℂ) (m : ℤ)
    (x : (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)) : ℂ × ℂ × ℂ × (P × P) :=
  (crossoverRankOneScalarLogReference k a m x,
    crossoverRankOneFiniteRegularDeterminantRatioReference k a m x,
    crossoverRankOneFiniteNormalFactorReference k a m x,
    crossoverRankOneReferencePathPair (‖a‖^2) ((k+1:ℕ):ℝ) m x)

theorem measurable_crossoverRankOneRegularLikelihoodReadout {l : ℕ} (hL : 3≤l+1)
    (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneRegularLikelihoodReadout (l:=l) k a m) :=
  (measurable_crossoverRankOneScalarLogReference _ _ _).prodMk
    ((measurable_crossoverRankOneFiniteRegularDeterminantRatioReference hL _ _ _).prodMk
      ((measurable_crossoverRankOneFiniteNormalFactorReference hL _ _ _).prodMk
        (continuous_crossoverRankOneReferencePathPair _ _ _).measurable))

def crossoverRankOneRegularLimitReadout (z : ℝ) (d : ℂ)
    (x : (ℝ × P) × (ℝ × P)) : ℂ × ℂ × ℂ × (P × P) :=
  (-(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ),d,
    crossoverSpatialOverlapReadout unitIntervalPathMean (x.1.2,x.2.2),x.1.2,x.2.2)

set_option maxHeartbeats 2600000 in
theorem exists_tendsto_crossoverRankOneRegularLikelihood_jointLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let q₀ : Icc (0:ℝ) (1-δ) := ⟨‖a₀‖^2,sq_nonneg _,by linarith only [hA]⟩
    let G := (zeroMeanGaussianLaw (crossoverScalarCubicVariance hδ hδ₁ q₀)).map
      (fun z : ℝ ↦ Real.sqrt τ*z)
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
    ∃ c : ℝ, 0<c ∧ ∀ m : ℤ,
      let Bm := B.map (fun f : P ↦ f+crossoverWindingPath m)
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod
        (crossoverRankOneInnovationLaw (l n))).map (crossoverRankOneRegularLikelihoodReadout (k n) (a n) m))
        atTop (𝓝 (((G.prod B).prod (G.prod Bm)).map (crossoverRankOneRegularLimitReadout z ((-1:ℂ)^m*(c:ℂ))))) := by
  intro q₀ G B z
  obtain ⟨c,hc,hD⟩ := exists_tendsto_measureReal_crossoverRankOneRegularDeterminant_positive_ratio_tail
    hδ hδ₁ a a₀ ha hA (Eventually.of_forall hBulk) l k hl hk hAspect
  refine ⟨c,hc,?_⟩
  intro m Bm
  let q (n : ℕ) : Icc (0:ℝ) (1-δ) := ⟨‖a n‖^2,sq_nonneg _,by linarith only [hBulk n]⟩
  let L n := l n+1
  let W n := ((k n+1:ℕ):ℝ)
  let Ω n := (Fin (L n) → ℝ) × (Fin (L n) → ℝ)
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let d := (-1:ℂ)^m*(c:ℂ)
  let w n := crossoverRankOneWindingMean (L n) m
  let I := (ℝ × P) × (ℝ × P)
  let O := ℂ × ℂ × ℂ × (P × P)
  let path (x : I) : P × P := (x.1.2,x.2.2)
  let log (x : I) : ℂ := -(x.1.1:ℂ)+Complex.I*(x.2.1:ℂ)+(z:ℂ)
  let F (n : ℕ) (x : I) : O :=
    (log x,d,crossoverSpatialOverlapReadout (ringPathSiteMean (L n)) (path x),path x)
  let F₀ := crossoverRankOneRegularLimitReadout z d
  let T (n : ℕ) : Ω n → I := Prod.map
    (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) 0) (crossoverRankOneCubicPathReadout (q n:ℝ) (W n) m)
  let X (n : ℕ) : Ω n → O := F n ∘ T n
  let Y (n : ℕ) : Ω n → O := crossoverRankOneRegularLikelihoodReadout (k n) (a n) m
  have hq : Tendsto q atTop (𝓝 q₀) := tendsto_subtype_rng.mpr (ha.norm.pow 2)
  have hW (n : ℕ) : 0<W n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hT (n : ℕ) : Measurable (T n) :=
    (measurable_crossoverRankOneCubicPathReadout _ _ _).prodMap (measurable_crossoverRankOneCubicPathReadout _ _ _)
  have hpath : Continuous path := continuous_fst.snd.prodMk continuous_snd.snd
  have hlog : Continuous log := by unfold log; fun_prop
  have hF (n : ℕ) : Continuous (F n) :=
    hlog.prodMk (continuous_const.prodMk (((continuous_crossoverSpatialOverlapReadout _).comp hpath).prodMk hpath))
  have hF₀ : Continuous F₀ :=
    hlog.prodMk (continuous_const.prodMk (((continuous_crossoverSpatialOverlapReadout _).comp hpath).prodMk hpath))
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have h₀ : B.map (fun f : P ↦ f+crossoverWindingPath 0)=B := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [ProbabilityMeasure.toMeasure_map,crossoverWindingPath_zero]
  have hLaw : Tendsto (fun n ↦ (ν n).map (T n)) atTop (𝓝 ((G.prod B).prod (G.prod Bm))) := by
    have h := tendsto_crossoverRankOneCubicPairedPath_productLaw hδ hδ₁ q q₀ hq l hl W hW hτ.le hAspect 0 m
    dsimp only at h
    change Tendsto (fun n ↦ (ν n).map (T n)) atTop
      (𝓝 ((G.prod (B.map (fun f : P ↦ f+crossoverWindingPath 0))).prod (G.prod Bm))) at h
    rwa [h₀] at h
  have hLawX : Tendsto (fun n ↦ (ν n).map (X n)) atTop
      (𝓝 (((G.prod B).prod (G.prod Bm)).map F₀)) := by
    have h := tendsto_probabilityMeasure_map_of_varying_readout hLaw F (fun n ↦ (hF n).measurable) F₀ hF₀
      (fun ψ hψ _ x₀ hx ↦ (hlog.tendsto x₀).comp hx |>.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds ((tendsto_crossoverSpatialOverlapReadout_of_tendsto
          (L ∘ ψ) (fun _ ↦ Nat.succ_pos _) (hL.comp hψ) ((hpath.tendsto x₀).comp hx)).prodMk_nhds
          ((hpath.tendsto x₀).comp hx))))
    refine h.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (hF n).measurable (hT n)
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverRankOneRegularLikelihoodReadout (hLen n) _ _ _
  refine tendsto_probabilityMeasure_map_of_coupling_tail ν (fun n ↦ (hF n).measurable.comp (hT n)) hY hLawX ?_
  intro ε hε
  have hS := tendsto_measureReal_crossoverRankOneScalarLogReference_sub_cubic hδ hδ₁ hτ
    a a₀ ha hA (Eventually.of_forall hBulk) l k hl hk hAspect m hε
  have hNor := tendsto_measureReal_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_tail hδ hδ₁
    a (Eventually.of_forall hBulk) l k hl hk hAspect m hε
  have hD' := hD m hε
  have hUpper := (hS.add hD').add hNor
  simp only [add_zero] at hUpper
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hUpper
  filter_upwards with n
  let C (x : Ω n) := crossoverRankOneCubicLogReference (q n:ℝ) (W n) (w n) z x
  let D (x : Ω n) := crossoverRankOneFiniteRegularDeterminantRatioReference (k n) (a n) m x
  let N (x : Ω n) := crossoverRankOneFiniteNormalFactorReference (k n) (a n) m x
  let S (x : Ω n) := crossoverRankOneScalarLogReference (k n) (a n) m x
  let R (x : Ω n) := crossoverRankOnePhysicalSpatialOverlap
    (crossoverRankOneScalarReference (q n:ℝ) (W n) x.1)
    (fun i ↦ crossoverRankOneScalarReference (q n:ℝ) (W n) x.2 i+w n)
  let A := {x : Ω n | ε<‖S x-C x‖}
  let E := {x : Ω n | ε<‖D x-d‖}
  let U := {x : Ω n | ε<‖N x-R x‖}
  let μ := (ν n : Measure (Ω n))
  have hX (x : Ω n) : X n x=(C x,d,R x,crossoverRankOneReferencePathPair (q n:ℝ) (W n) m x) := by
    have hm : crossoverRankOneWindingMean (L n) 0=0 := by simp [crossoverRankOneWindingMean]
    have hp : path (T n x)=crossoverRankOneReferencePathPair (q n:ℝ) (W n) m x := by
      change (crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x.1+crossoverWindingPath 0,
        crossoverRankOneScalarReferencePath (q n:ℝ) (W n) x.2+crossoverWindingPath m)=_
      rw [crossoverWindingPath_zero,add_zero]
      rfl
    change (log (T n x),d,crossoverSpatialOverlapReadout _ (path (T n x)),path (T n x))=_
    rw [hp,crossoverRankOneReferencePathPair,← crossoverRankOnePhysicalSpatialOverlap_eq_reference_readout]
    congr 1
    change -(crossoverRankOneReferenceCubicAction (q n:ℝ) (W n)
      (crossoverRankOneWindingMean (L n) 0) x.1:ℂ)+
      Complex.I*(crossoverRankOneReferenceCubicAction (q n:ℝ) (W n) (w n) x.2:ℂ)+(z:ℂ)=C x
    rw [hm]
    rfl
  have hYx (x : Ω n) : Y n x=(S x,D x,N x,crossoverRankOneReferencePathPair (q n:ℝ) (W n) m x) := rfl
  have hDist (x : Ω n) : dist (Y n x) (X n x)=max ‖S x-C x‖ (max ‖D x-d‖ ‖N x-R x‖) := by
    rw [hX,hYx,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    simp only [dist_eq_norm]
  have hSub : {x : Ω n | ε<dist (Y n x) (X n x)}⊆(A∪E)∪U := by
    intro x hx
    change ε<dist (Y n x) (X n x) at hx
    rw [hDist,lt_max_iff,lt_max_iff] at hx
    exact or_assoc.mpr hx
  change μ.real {x : Ω n | ε<dist (Y n x) (X n x)}≤μ.real A+μ.real E+μ.real U
  exact ((measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)

end NHBandPoisson
