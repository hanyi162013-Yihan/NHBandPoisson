module

public import NHBandPoisson.CrossoverArcOrderedWindingFubini
public import NHBandPoisson.CrossoverArcOrderedTimeVolume

/-! The Gaussian winding envelope times the simplex volume is summable
jointly in the two series indices, uniformly on compact source disks. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "V[" n "]" => (Fin (2*(n+1))→ℝ)

theorem summable_crossoverArcOrderedWinding_majorant {T R : ℝ} (hT : 0<T) (hR : 0≤R) :
    Summable (fun p : ℕ×ℤ ↦
      (R^p.1/((2*(p.1+1)).factorial:ℝ))*(Real.exp (T/8)*crossoverGaussianWindingWeight T p.2)) := by
  let f (n : ℕ) := R^n/((2*(n+1)).factorial:ℝ)
  let g (m : ℤ) := Real.exp (T/8)*crossoverGaussianWindingWeight T m
  have hf : Summable f := (Real.summable_pow_div_factorial R).of_nonneg_of_le
    (fun _ ↦ by dsimp only [f]; positivity) (fun n ↦ by
      have hFact : (n.factorial:ℝ)≤((2*(n+1)).factorial:ℝ) := by
        exact_mod_cast Nat.factorial_le (show n≤2*(n+1) by omega)
      exact div_le_div_of_nonneg_left (pow_nonneg hR _) (by positivity) hFact)
  have hg : Summable g := (summable_crossoverGaussianWindingWeight hT).mul_left _
  change Summable (fun p : ℕ×ℤ ↦ f p.1*g p.2)
  apply (summable_prod_of_nonneg (show 0≤(fun p : ℕ×ℤ ↦ f p.1*g p.2) from
    fun p ↦ by dsimp only [f,g,crossoverGaussianWindingWeight]; positivity)).mpr
  refine ⟨fun n ↦ hg.mul_left (f n),?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

theorem summable_crossoverArcOrderedWinding_integral_norm {T R : ℝ} (hT : 0<T) (hR : 0≤R)
    (reverse : Bool) (mark : ∀ n, V[n]→ℂ) (hm : ∀ n, Measurable (mark n))
    (hBound : ∀ n, ∀ t∈crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1, ‖mark n t‖≤1) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let ν (n : ℕ) := (volume : Measure V[n]).restrict (crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1)
    Summable (fun p : ℕ×ℤ ↦ R^p.1*
      (∫ u, ‖crossoverArcOrderedMarkedWindingWord T p.2 reverse (mark p.1) u‖ ∂(ν p.1).prod μ)) := by
  intro μ ν
  apply (summable_crossoverArcOrderedWinding_majorant hT hR).of_nonneg_of_le
  · intro p
    exact mul_nonneg (pow_nonneg hR _) (integral_nonneg fun _ ↦ norm_nonneg _)
  · rintro ⟨n,m⟩
    have hI := (integrable_and_integral_norm_crossoverArcOrderedMarkedWindingWord hT.le
      m reverse (mark n) (hm n) (hBound n)).2
    have hVol : (ν n).real univ=1/((2*(n+1)).factorial:ℝ) := by
      change (volume.restrict (crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1)).real univ=_
      rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def]
      simpa only [one_pow] using measureReal_crossoverArcOrderedTimeSimplex (2*(n+1)) zero_le_one
    change R^n*(∫ u,‖crossoverArcOrderedMarkedWindingWord T m reverse (mark n) u‖ ∂(ν n).prod μ)≤_
    change _≤(ν n).real univ*(Real.exp (T/8)*crossoverGaussianWindingWeight T m) at hI
    rw [hVol] at hI
    convert mul_le_mul_of_nonneg_left hI (pow_nonneg hR n) using 1
    ring

end NHBandPoisson
