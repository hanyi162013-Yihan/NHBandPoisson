module

public import NHBandPoisson.CompactLaplaceCoordinates

/-! Products of Laplace coordinates test weak convergence on a pair
of observation spaces. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace NHBandPoisson

variable {X T : Type*} [TopologicalSpace X]

def productLaplace (L : X→T→Icc (0:ℝ) 1) (p : X×X) (f : T×T) : Icc (0:ℝ) 1 :=
  ⟨(L p.1 f.1:ℝ)*(L p.2 f.2:ℝ),mul_nonneg (L p.1 f.1).property.1 (L p.2 f.2).property.1,
    (mul_le_of_le_one_left (L p.2 f.2).property.1 (L p.1 f.1).property.2).trans (L p.2 f.2).property.2⟩

theorem isEmbedding_productLaplace [Zero T] (L : X→T→Icc (0:ℝ) 1) (hL : IsEmbedding L)
    (hZero : ∀ x,(L x 0:ℝ)=1) : IsEmbedding (productLaplace L) := by
  let P := productLaplace L
  let axes (u : T×T→Icc (0:ℝ) 1) : (T→Icc (0:ℝ) 1)×(T→Icc (0:ℝ) 1) :=
    (fun f ↦ u (f,0),fun g ↦ u (0,g))
  have hP : Continuous P := by
    apply continuous_pi
    intro f
    exact ((continuous_subtype_val.comp ((continuous_apply f.1).comp
      (hL.continuous.comp continuous_fst))).mul
      (continuous_subtype_val.comp ((continuous_apply f.2).comp
        (hL.continuous.comp continuous_snd)))).subtype_mk _
  have hAxes : Continuous axes :=
    (continuous_pi fun f ↦ continuous_apply (f,0)).prodMk
      (continuous_pi fun g ↦ continuous_apply (0,g))
  have hEq : axes ∘ P = Prod.map L L := by
    funext p
    apply Prod.ext
    · funext f
      apply Subtype.ext
      change (L p.1 f:ℝ)*(L p.2 0:ℝ)=(L p.1 f:ℝ)
      rw [hZero,mul_one]
    · funext g
      apply Subtype.ext
      change (L p.1 0:ℝ)*(L p.2 g:ℝ)=(L p.2 g:ℝ)
      rw [hZero,one_mul]
  have hComp : IsEmbedding (axes ∘ P) := hEq ▸ hL.prodMap hL
  exact ⟨IsInducing.of_comp hP hAxes hComp.isInducing,
    fun p q hpq ↦ hComp.injective (congrArg axes hpq)⟩

theorem tendsto_of_productLaplace [Zero T] [Add T] [MeasurableSpace X]
    [OpensMeasurableSpace (X×X)]
    (L : X→T→Icc (0:ℝ) 1) (he : IsEmbedding L)
    (hZero : ∀ x,(L x 0:ℝ)=1) (hAdd : ∀ x f g,(L x (f+g):ℝ)=(L x f:ℝ)*(L x g:ℝ))
    {μ : ProbabilityMeasure (X×X)} {μs : ℕ→ProbabilityMeasure (X×X)}
    (hμ : (μ:Measure (X×X)).InnerRegularWRT IsCompact IsOpen)
    (h : ∀ f : T×T,Tendsto (fun n ↦ ∫ p,(productLaplace L p f:ℝ) ∂μs n)
      atTop (𝓝 (∫ p,(productLaplace L p f:ℝ) ∂μ))) : Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_of_laplaceCoordinates (productLaplace L) (isEmbedding_productLaplace L he hZero) ?_ ?_ hμ h
  · intro p
    change (L p.1 0:ℝ)*(L p.2 0:ℝ)=1
    rw [hZero,hZero,one_mul]
  · intro p f g
    change (L p.1 (f.1+g.1):ℝ)*(L p.2 (f.2+g.2):ℝ)=
      ((L p.1 f.1:ℝ)*(L p.2 f.2:ℝ))*((L p.1 g.1:ℝ)*(L p.2 g.2:ℝ))
    rw [hAdd,hAdd]
    ring

end NHBandPoisson
