module

public import NHBandPoisson.CrossoverRankOneExactRadialWinding
public import NHBandPoisson.CrossoverRankOneContinuumPalmIntegration

/-! The exact regular radial integrals have a positive limiting
unit mass. Normalizing them gives the continuum Palm profile. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 1300000 in
theorem exists_tendsto_crossoverRankOneExactRadialPalmProfile
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hτ : 0<τ)
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n, δ≤1-‖a n‖^2)
    (l k : ℕ → ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n, 3≤l n+1)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((k n+1:ℕ):ℝ)) atTop (𝓝 τ)) :
    let T := (3*τ/(2*(1-‖a₀‖^2))).toNNReal
    ∃ r d : ℝ, 0<r ∧ 0<d ∧ ∀ {ρ : ℝ}, 0<ρ → ρ≤r →
      let F (n : ℕ) (g : P → ℂ) := crossoverRankOneExactRadialWindingIntegral (l:=l n) ρ (k n) (a n)
        (fun p ↦ g (unitIntervalNormalizedExponentialPath 1 p.1))
      Tendsto (fun n ↦ F n (fun _ ↦ 1)) atTop (𝓝 (d:ℂ)) ∧
      ∀ (g : P → ℂ), Continuous g → ∀ {M : ℝ}, 0≤M → (∀ p, ‖g p‖≤M) →
        Tendsto (fun n ↦ F n g/F n (fun _ ↦ 1)) atTop
          (𝓝 (∫ p, g p ∂crossoverRankOnePalmProfileLaw T)) := by
  intro T
  let z := crossoverReferenceLowerAngularLimit (‖a₀‖^2) τ
  let S := 3*τ/(2*(1-‖a₀‖^2))
  have hQ : 0<1-‖a₀‖^2 := hδ.trans_le hA
  have hS : 0<S := by unfold S; positivity
  have hT : 0<T := Real.toNNReal_pos.mpr hS
  have hTS : (T:ℝ)=S := Real.coe_toNNReal _ hS.le
  obtain ⟨r,c,hr,hc,H⟩ := exists_tendsto_crossoverRankOneExactRadialWindingIntegral
    hδ hδ₁ hτ a a₀ ha hA hBulk l k hl hk hLen hAspect
  let d := Real.exp z*c
  have hd : 0<d := mul_pos (Real.exp_pos _) hc
  refine ⟨r,d,hr,hd,?_⟩
  intro ρ hρ hCut F
  have h (g : P → ℂ) (hg : Continuous g) {M : ℝ} (hM : 0≤M) (hgM : ∀ p, ‖g p‖≤M) :
      Tendsto (fun n ↦ F n g) atTop (𝓝 ((d:ℂ)*(∫ p, g p ∂crossoverRankOnePalmProfileLaw T))) := by
    let φ (p : P × P) := g (unitIntervalNormalizedExponentialPath 1 p.1)
    have hφ : Continuous φ := hg.comp ((continuous_unitIntervalNormalizedExponentialPath 1).comp continuous_fst)
    have h := H hρ hCut φ hφ hM (fun p ↦ hgM _)
    change Tendsto (fun n ↦ F n g) atTop
      (𝓝 ((Complex.exp (z:ℂ)*(c:ℂ))*crossoverRankOneContinuumWindingIntegral S φ)) at h
    rw [← hTS,crossoverRankOneContinuumWindingIntegral_eq_palmProfileLaw T hT g hg hM hgM,
      ← Complex.ofReal_exp,← Complex.ofReal_mul] at h
    exact h
  let : IsProbabilityMeasure (crossoverRankOnePalmProfileLaw T) := isProbabilityMeasure_crossoverRankOnePalmProfileLaw hT
  have h₁ := h (fun _ ↦ 1) continuous_const zero_le_one (fun _ ↦ by simp)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h₁
  refine ⟨h₁,?_⟩
  intro g hg M hM hgM
  have hDc : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hDiv := (h g hg hM hgM).div h₁ hDc
  rwa [mul_div_cancel_left₀ _ hDc] at hDiv

end NHBandPoisson
