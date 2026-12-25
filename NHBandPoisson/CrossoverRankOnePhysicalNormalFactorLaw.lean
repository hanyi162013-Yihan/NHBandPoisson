module

public import NHBandPoisson.CrossoverRankOneNormalFactorMeasurable
public import NHBandPoisson.WeakProbabilityCouplingTail

/-! The finite-width normal factor has the Brownian spatial
overlap limit in law on each fixed Gaussian winding sector. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval, ℝ)

def crossoverRankOneFiniteNormalFactorReference {l : ℕ}
    (k : ℕ) (a : ℂ) (m : ℤ) (x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ)) : ℂ :=
  let b := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.1
  let y i := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.2 i+
    crossoverRankOneWindingMean (l+1) m
  let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
  crossoverRankOnePhysicalNormalFactor a b y D

theorem measurable_crossoverRankOneFiniteNormalFactorReference {l : ℕ} (hL : 3≤l+1) (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneFiniteNormalFactorReference (l:=l) k a m) := by
  let z := crossoverRankOneScalarReference (l:=l) (‖a‖^2) ((k+1:ℕ):ℝ)
  let t := crossoverRankOneWindingMean (l+1) m
  have hZ : Measurable z := (continuous_crossoverRankOneScalarReference _ _).measurable
  have hb : Measurable (fun x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ) ↦ z x.1) :=
    hZ.comp measurable_fst
  have hy : Measurable (fun x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ) ↦ fun i ↦ z x.2 i+t) := by
    apply measurable_pi_iff.mpr
    exact fun i ↦ (((measurable_pi_apply i).comp hZ).comp measurable_snd).add_const _
  exact measurable_crossoverRankOnePhysicalNormalFactor a hb hy
    (measurable_crossoverRankOneRegularSiteEdge hL a hb hy ((measurable_crossoverRankOneFiniteRegularMean k a).comp hy))

theorem tendsto_crossoverRankOneFiniteNormalFactor_referenceLaw
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1) (hτ : 0≤τ)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) (m : ℤ) :
    let B := crossoverBrownianBridgePathLaw (3*τ/(2*(1-‖a₀‖^2)))
    Tendsto (fun n ↦ ((crossoverRankOneInnovationLaw (l n)).prod
        (crossoverRankOneInnovationLaw (l n))).map
        (crossoverRankOneFiniteNormalFactorReference (k n) (a n) m))
      atTop (𝓝 ((B.prod (B.map (fun f : P ↦ f+crossoverWindingPath m))).map
        (crossoverSpatialOverlapReadout unitIntervalPathMean))) := by
  intro B
  let ν n := (crossoverRankOneInnovationLaw (l n)).prod (crossoverRankOneInnovationLaw (l n))
  let W (n : ℕ) := ((k n+1:ℕ):ℝ)
  let q (n : ℕ) := ‖a n‖^2
  let q₀ := ‖a₀‖^2
  let Ω (n : ℕ) := (Fin (l n+1) → ℝ)×(Fin (l n+1) → ℝ)
  let b (n : ℕ) (x : Ω n) := crossoverRankOneScalarReference (q n) (W n) x.1
  let y (n : ℕ) (x : Ω n) (i : Fin (l n+1)) :=
    crossoverRankOneScalarReference (q n) (W n) x.2 i+crossoverRankOneWindingMean (l n+1) m
  let X (n : ℕ) (x : Ω n) := crossoverRankOnePhysicalSpatialOverlap (b n x) (y n x)
  let Y (n : ℕ) := crossoverRankOneFiniteNormalFactorReference (l:=l n) (k n) (a n) m
  have hX (n : ℕ) : Measurable (X n) := by
    have he : X n = fun x ↦ crossoverSpatialOverlapReadout (ringPathSiteMean (l n+1))
        (crossoverRankOneScalarReferencePath (q n) (W n) x.1,
         crossoverRankOneScalarReferencePath (q n) (W n) x.2+crossoverWindingPath m) :=
      funext fun x ↦ crossoverRankOnePhysicalSpatialOverlap_eq_reference_readout (q n) (W n) x m
    rw [he]
    have hF := (continuous_crossoverRankOneScalarReferencePath (l:=l n) (q n) (W n)).measurable
    exact (continuous_crossoverSpatialOverlapReadout _).measurable.comp
      ((hF.comp measurable_fst).prodMk ((hF.comp measurable_snd).add_const _))
  have hY (n : ℕ) : Measurable (Y n) := measurable_crossoverRankOneFiniteNormalFactorReference (hLen n) _ _ _
  have hQ : Tendsto q atTop (𝓝 q₀) := ha.norm.pow 2
  have hLQ (n : ℕ) : q n≤1-δ := by dsimp [q]; linarith only [hBulk n]
  have hQ₀ : q₀<1 := by dsimp [q₀]; linarith only [hA,hδ]
  have hR : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ) := by
    simpa only [W,Nat.cast_add,Nat.cast_one] using hAspect
  have hLaw := tendsto_crossoverRankOnePhysicalSpatialOverlap_referenceLaw q (sq_nonneg ‖a₀‖) hQ₀
    hδ hδ₁ (fun _ ↦ sq_nonneg _) hLQ hQ l (fun n ↦ (by norm_num : 2≤3).trans (hLen n)) hl W (fun _ ↦ by positivity) hτ hR m
  have hTail (ε : ℝ) (hε : 0<ε) :
      Tendsto (fun n ↦ (ν n : Measure (Ω n)).real
        {x | ε<dist (Y n x) (X n x)}) atTop (𝓝 0) := by
    simp only [dist_eq_norm,ν,ProbabilityMeasure.toMeasure_prod]
    exact tendsto_measureReal_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_tail hδ hδ₁
      a (Eventually.of_forall hBulk) l k hl hk hAspect m hε
  exact tendsto_probabilityMeasure_map_of_coupling_tail ν hX hY hLaw hTail

end NHBandPoisson
