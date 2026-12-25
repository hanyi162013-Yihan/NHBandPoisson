module

public import NHBandPoisson.CrossoverCenterFactorialCoarea
public import NHBandPoisson.CrossoverCenterFiniteRotation
public import NHBandPoisson.CrossoverCenterRankTwoFormula

/-! Translation and circular symmetry of the canonical critical correlation functions. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k+1)

theorem crossoverCenterCanonicalLimit_translate (k : ℕ) {τ : ℝ} (hτ : 0<τ)
    (ξ : F[k]→ℂ) (a : ℂ) :
    (crossoverCenterCanonicalLimit k hτ (fun i ↦ ξ i+a)).re=(crossoverCenterCanonicalLimit k hτ ξ).re := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  obtain ⟨_,_,h⟩ := crossoverCenterCanonicalLimit_convergence k L id hL tendsto_id hτ hRatio
  have hL' : Tendsto (fun n ↦ 1+L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) hL
  have hRatio' : Tendsto (fun n ↦ ((1+L n:ℕ)+1:ℝ)/(((k+1)+n:ℕ):ℝ)) atTop (𝓝 τ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hRatio
  exact crossoverCenterCriticalLimit_translate k (fun n ↦ 1+L n) id hL' tendsto_id hτ hRatio'
    (fun d ↦ (crossoverCenterCanonicalLimit k hτ d).re) h ξ a

theorem crossoverCenterCanonicalLimit_rotate (k : ℕ) {τ : ℝ} (hτ : 0<τ)
    (ξ : F[k]→ℂ) (a : Circle) :
    (crossoverCenterCanonicalLimit k hτ ((a:ℂ) • ξ)).re=(crossoverCenterCanonicalLimit k hτ ξ).re := by
  obtain ⟨L,hL,hRatio⟩ := crossoverCenterCanonicalLimit_aspectSchedule k hτ
  obtain ⟨_,_,h⟩ := crossoverCenterCanonicalLimit_convergence k L id hL tendsto_id hτ hRatio
  have hRot := h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ((a:ℂ) • ξ))
  have hCtr := h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ ξ)
  refine tendsto_nhds_unique (hRot.congr ?_) hCtr
  intro n
  exact crossoverSpatialFiniteDividedHaarTest_one_rotate k (1+L n) _ n
    (crossoverCenterFiniteResponseOrdering k (1+L n) n) a ξ

theorem crossoverCenterFactorialDensity_rotate (k : ℕ) (C : (F[k]→ℂ)→ℝ)
    (hC : ∀ ξ (a : Circle),C ((a:ℂ) • ξ)=C ξ) (ξ : F[k]→ℂ) (a : Circle) :
    crossoverCenterFactorialDensity k C ((a:ℂ) • ξ)=crossoverCenterFactorialDensity k C ξ := by
  simp only [crossoverCenterFactorialDensity,hC,det_vandermonde_complex_smul,
    norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]

def crossoverCenterCanonicalFactorialDensity (k : ℕ) {τ : ℝ} (hτ : 0<τ) (ξ : F[k]→ℂ) : ℝ :=
  crossoverCenterFactorialDensity k (fun x ↦ (crossoverCenterCanonicalLimit k hτ x).re) ξ

theorem crossoverCenterCanonicalFactorialDensity_translate (k : ℕ) {τ : ℝ} (hτ : 0<τ)
    (ξ : F[k]→ℂ) (a : ℂ) :
    crossoverCenterCanonicalFactorialDensity k hτ (fun i ↦ ξ i+a)=
      crossoverCenterCanonicalFactorialDensity k hτ ξ :=
  crossoverCenterFactorialDensity_translate k _ (crossoverCenterCanonicalLimit_translate k hτ) ξ a

theorem crossoverCenterCanonicalFactorialDensity_rotate (k : ℕ) {τ : ℝ} (hτ : 0<τ)
    (ξ : F[k]→ℂ) (a : Circle) :
    crossoverCenterCanonicalFactorialDensity k hτ ((a:ℂ) • ξ)=
      crossoverCenterCanonicalFactorialDensity k hτ ξ :=
  crossoverCenterFactorialDensity_rotate k _ (crossoverCenterCanonicalLimit_rotate k hτ) ξ a

theorem crossoverCenterCanonicalFactorialDensity_rankTwo {τ : ℝ} (hτ : 0<τ) (d : Fin 2→ℂ) :
    crossoverCenterCanonicalFactorialDensity 1 hτ d =
      ‖d 0-d 1‖^2*(crossoverCenterCanonicalLimit 1 hτ d).re/Real.pi^2 := by
  have hD : (Matrix.vandermonde d).det=d 1-d 0 := by
    rw [Matrix.det_fin_two]
    norm_num [Matrix.vandermonde_apply]
  unfold crossoverCenterCanonicalFactorialDensity crossoverCenterFactorialDensity
  change ‖(Matrix.vandermonde d).det‖^2*(crossoverCenterCanonicalLimit 1 hτ d).re /
    (Real.pi^2 * ∏ j : Fin 2,(j.val.factorial:ℝ))=_
  rw [hD,norm_sub_rev]
  norm_num [Fin.prod_univ_two]

theorem tendstoLocallyUniformly_crossoverCenterRankTwo
    (l W : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hW : Tendsto W atTop atTop)
    {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(W n:ℝ)) atTop (𝓝 τ)) :
    let p n := W n-2
    let T := τ/(2/3)
    let hT : 0<T := div_pos hτ (by norm_num)
    let B := crossoverCenterCompactBridge 1 hT
    let F := crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) 1 (crossoverCholeskyEndpointZero 1)
    let μ := ((complexUnitaryHaar (Fin 2)).prod
      (ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℂ))).prod
        ((B:Measure C(unitInterval,EuclideanSpace ℂ (Fin 2×Fin 2))).prod
          (F:Measure (C(unitInterval,Fin 2→ℝ)×C(unitInterval,Fin 2→Fin 2→ℂ))))
    TendstoLocallyUniformly
      (fun n ξ ↦ crossoverCenterFiniteResponse 1 (l n) (p n)
        (crossoverCenterFiniteResponseOrdering 1 (l n) (p n)) ξ)
      (fun ξ ↦ ((((T^2/(2*Real.pi)*crossoverRankTwoHeatSum T:ℝ):ℂ) *
        ∫ z,crossoverCenterRankTwoIntegrand τ ξ z ∂μ)).re) atTop := by
  intro p T hT B F μ
  exact (tendstoLocallyUniformly_crossoverCenterFiniteResponse 1 l W hl hW hτ hRatio).congr_right
    (fun d ↦ congrArg Complex.re (crossoverCenterCanonicalLimit_rankTwo hτ d).2)

end NHBandPoisson
