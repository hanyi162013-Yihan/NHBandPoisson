module

public import NHBandPoisson.CrossoverRankOnePhysicalNormalFactorLaw
public import NHBandPoisson.CrossoverRankOneRegularDeterminantLimit

/-! The finite-width regular determinant and physical normal factor
have a joint fixed-winding limit on the Gaussian reference space. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

def crossoverRankOneFiniteRegularDeterminantRatioReference {l : ℕ}
    (k : ℕ) (a : ℂ) (m : ℤ) (x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ)) : ℂ :=
  let b := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.1
  let y i := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.2 i+
    crossoverRankOneWindingMean (l+1) m
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
  D.det/(ginibreFlatAugmentedSiteEdge (l+1) a).det

theorem measurable_crossoverRankOneFiniteRegularDeterminantRatioReference {l : ℕ}
    (hL : 3≤l+1) (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneFiniteRegularDeterminantRatioReference (l:=l) k a m) := by
  let Ω := (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ)
  let z := crossoverRankOneScalarReference (l:=l) (‖a‖^2) ((k+1:ℕ):ℝ)
  let t := crossoverRankOneWindingMean (l+1) m
  have hZ : Measurable z := (continuous_crossoverRankOneScalarReference _ _).measurable
  have hb : Measurable (fun x : Ω ↦ z x.1) := hZ.comp measurable_fst
  have hy : Measurable (fun x : Ω ↦ fun i ↦ z x.2 i+t) :=
    measurable_pi_iff.mpr fun i ↦ (((measurable_pi_apply i).comp hZ).comp measurable_snd).add_const _
  have hD := measurable_crossoverRankOneRegularSiteEdge hL a hb hy
    ((measurable_crossoverRankOneFiniteRegularMean k a).comp hy)
  exact (continuous_id.matrix_det.measurable.comp hD).div_const _

set_option maxHeartbeats 1200000 in
theorem exists_tendsto_crossoverRankOneFiniteDeterminantNormal_referenceLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1) (hτ : 0≤τ)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    ∃ c : ℝ, 0<c ∧ ∀ m : ℤ,
      Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod
          (crossoverRankOneInnovationLaw (l n))).map (fun x ↦
            crossoverRankOneFiniteRegularDeterminantRatioReference (k n) (a n) m x*
            crossoverRankOneFiniteNormalFactorReference (k n) (a n) m x))
        atTop (𝓝 ((B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).map
          (fun p ↦ ((-1:ℂ)^m*(c:ℂ))*crossoverSpatialOverlapReadout unitIntervalPathMean p))) := by
  intro B
  obtain ⟨c,hc,hCD⟩ := exists_tendsto_measureReal_crossoverRankOneRegularDeterminant_positive_ratio_tail
    hδ hδ₁ a a₀ ha hA (Eventually.of_forall hBulk) l k hl hk hAspect
  refine ⟨c,hc,?_⟩
  intro m
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let Ω (n : ℕ) := (Fin (l n+1) → ℝ)×(Fin (l n+1) → ℝ)
  let N (n : ℕ) := crossoverRankOneFiniteNormalFactorReference (l:=l n) (k n) (a n) m
  let D (n : ℕ) := crossoverRankOneFiniteRegularDeterminantRatioReference (l:=l n) (k n) (a n) m
  let d := (-1:ℂ)^m*(c:ℂ)
  let Q := B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))
  let V := crossoverSpatialOverlapReadout unitIntervalPathMean
  let X (n : ℕ) (x : Ω n) := (d,N n x)
  let Y (n : ℕ) (x : Ω n) := (D n x,N n x)
  let F (z : ℂ) := (d,z)
  have hF : Continuous F := continuous_const.prodMk continuous_id
  have hN (n : ℕ) : Measurable (N n) :=
    measurable_crossoverRankOneFiniteNormalFactorReference (hLen n) _ _ _
  have hD (n : ℕ) : Measurable (D n) :=
    measurable_crossoverRankOneFiniteRegularDeterminantRatioReference (hLen n) _ _ _
  have hX (n : ℕ) : Measurable (X n) := measurable_const.prodMk (hN n)
  have hY (n : ℕ) : Measurable (Y n) := (hD n).prodMk (hN n)
  have hMap {U V Z : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Z]
      (μ : ProbabilityMeasure U) {f : U → V} {g : V → Z} (hg : Measurable g) (hf : Measurable f) :
      (μ.map f).map g = μ.map (g ∘ f) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hg hf
  have hLaw : Tendsto (fun n ↦ (ν n).map (X n)) atTop (𝓝 (Q.map (F∘V))) := by
    have h := tendsto_crossoverRankOneFiniteNormalFactor_referenceLaw hδ hδ₁ a a₀ ha
      hA hBulk l k hl hk hLen hτ hAspect m
    change Tendsto (fun n ↦ (ν n).map (N n)) atTop (𝓝 (Q.map V)) at h
    have hV := (continuous_crossoverSpatialOverlapReadout unitIntervalPathMean).measurable
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hF
    have he : (Q.map V).map F=Q.map (F ∘ V) := hMap Q hF.measurable hV
    rw [he] at h'
    refine h'.congr fun n ↦ ?_
    exact hMap (ν n) hF.measurable (hN n)
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n : Measure (Ω n)).real {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    have hEq (n : ℕ) (x : Ω n) : dist (Y n x) (X n x)=‖D n x-d‖ := by
      change dist (D n x,N n x) (d,N n x)=_
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm]
    simp only [hEq,ν,ProbabilityMeasure.toMeasure_prod]
    exact hCD m hε
  have hYLaw := tendsto_probabilityMeasure_map_of_coupling_tail ν hX hY hLaw hTail
  let M (z : ℂ × ℂ) := z.1*z.2
  have hMul : Continuous M := continuous_fst.mul continuous_snd
  have hV := (continuous_crossoverSpatialOverlapReadout unitIntervalPathMean).measurable
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hYLaw hMul
  have he : (Q.map (F ∘ V)).map M=Q.map (M ∘ (F ∘ V)) :=
    hMap Q hMul.measurable (hF.measurable.comp hV)
  rw [he] at h
  refine h.congr fun n ↦ ?_
  exact hMap (ν n) hMul.measurable (hY n)

end NHBandPoisson
