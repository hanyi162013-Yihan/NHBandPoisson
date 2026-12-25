module

public import NHBandPoisson.CrossoverArcBipartiteBridgeTransfer
public import NHBandPoisson.CrossoverArcOrderedWindingAbsoluteSeries

/-! The actual weighted bridge words are jointly summable in their
integrated norm over both sources of the expansion. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcWeightedBridgeWord (T d : ℝ) (n : ℕ) (m : ℤ) (reverse : Bool) (f : P×P) : ℂ :=
  (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
    crossoverArcBridgeAlternatingWord (n+1) m reverse (crossoverArcIntervalMark d) f)

theorem integrable_and_integral_norm_crossoverArcWeightedBridgeWord {T : ℝ} (hT : 0≤T)
    (d : ℝ) (n : ℕ) (m : ℤ) (reverse : Bool) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let ν := (volume : Measure (Fin (2*(n+1))→ℝ)).restrict
      (crossoverArcOrderedTimeSimplex (2*(n+1)) 0 1)
    let G := crossoverArcOrderedMarkedWindingWord T m reverse
      (crossoverArcBridgeMarkProduct (n:=n+1) reverse (crossoverArcIntervalMark d))
    Integrable (crossoverArcWeightedBridgeWord T d n m reverse) μ ∧
      (∫ f,‖crossoverArcWeightedBridgeWord T d n m reverse f‖ ∂μ)≤
        ∫ u,‖G u‖ ∂ν.prod μ := by
  intro μ ν G
  let h := crossoverArcIntervalMark d
  have hm : Measurable h := measurable_crossoverArcIntervalMark d
  have hBound (x : ℝ) : ‖h x‖≤1 := norm_crossoverArcIntervalMark_le_one d x
  have hJ : Integrable G (ν.prod μ) :=
    (integrable_and_integral_norm_crossoverArcOrderedMarkedWindingWord hT m reverse _
      (measurable_crossoverArcBridgeMarkProduct reverse h hm)
      (fun _ ht ↦ norm_crossoverArcBridgeMarkProduct_le_one reverse h (fun x _ ↦ hBound x) ht)).1
  have hEq (f : P×P) : crossoverArcWeightedBridgeWord T d n m reverse f=∫ t,G (t,f) ∂ν :=
    crossoverArcBridgeAlternatingWord_eq_orderedWindingIntegral (n+1) T m reverse h hm
      (fun x _ ↦ hBound x) f
  have hI := hJ.integral_prod_right
  rw [funext hEq]
  refine ⟨hI,?_⟩
  rw [integral_prod_symm _ hJ.norm]
  exact integral_mono_ae hI.norm hJ.integral_norm_prod_right
    (.of_forall fun f ↦ norm_integral_le_integral_norm (fun t ↦ G (t,f)))

theorem summable_integral_norm_crossoverArcWeightedBridgeWord {T R : ℝ} (hT : 0<T)
    (hR : 0≤R) (d : ℝ) (reverse : Bool) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    Summable (fun p : ℕ×ℤ ↦ R^p.1*(∫ f,‖crossoverArcWeightedBridgeWord T d p.1 p.2 reverse f‖ ∂μ)) := by
  intro μ
  let h := crossoverArcIntervalMark d
  have hm : Measurable h := measurable_crossoverArcIntervalMark d
  have hBound (x : ℝ) : ‖h x‖≤1 := norm_crossoverArcIntervalMark_le_one d x
  have hS := summable_crossoverArcOrderedWinding_integral_norm hT hR reverse
    (fun n ↦ crossoverArcBridgeMarkProduct (n:=n+1) reverse h)
    (fun _ ↦ measurable_crossoverArcBridgeMarkProduct reverse h hm)
    (fun _ _ ht ↦ norm_crossoverArcBridgeMarkProduct_le_one reverse h (fun x _ ↦ hBound x) ht)
  refine hS.of_nonneg_of_le (fun p ↦ mul_nonneg (pow_nonneg hR _) (integral_nonneg fun _ ↦ norm_nonneg _)) ?_
  exact fun p ↦ mul_le_mul_of_nonneg_left
    (integrable_and_integral_norm_crossoverArcWeightedBridgeWord hT.le d p.1 p.2 reverse).2 (pow_nonneg hR _)

end NHBandPoisson
