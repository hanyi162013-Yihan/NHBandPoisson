module

public import NHBandPoisson.CrossoverArcBridgePhaseProduct

/-! The alternating bridge fields give chronological heat integrals. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

def crossoverArcBridgeAlternatingWord (n : ℕ) (m : ℤ) (reverse : Bool)
    (h : ℝ→ℂ) (f : P×P) : ℂ :=
  let q (x : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f x)
  let p (x : ℝ) := h x*Complex.exp (-crossoverArcBridgePhaseOnLine m f x)
  crossoverArcAlternatingIntegral (2*n) (if reverse then p else q) (if reverse then q else p) 1

theorem exists_crossoverArcBridgeFields_bound (m : ℤ) (h : ℝ→ℂ) (f : P×P)
    (hb : ∀ x∈Icc (0:ℝ) 1, ‖h x‖≤1) :
    ∃ R : ℝ, 0≤R ∧
      (∀ x∈Icc (0:ℝ) 1, ‖Complex.exp (crossoverArcBridgePhaseOnLine m f x)‖≤R) ∧
      (∀ x∈Icc (0:ℝ) 1, ‖h x*Complex.exp (-crossoverArcBridgePhaseOnLine m f x)‖≤R) := by
  let q (x : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f x)
  let qInv (x : ℝ) := Complex.exp (-crossoverArcBridgePhaseOnLine m f x)
  have hField := continuous_crossoverArcBridgePhaseOnLine m f
  have hq : Continuous q := Complex.continuous_exp.comp hField
  have hqInv : Continuous qInv := Complex.continuous_exp.comp hField.neg
  let H (x : ℝ) := max ‖q x‖ ‖qInv x‖
  have hH : Continuous H := hq.norm.max hqInv.norm
  obtain ⟨R,hR⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨R,(norm_nonneg (H 0)).trans (hR 0 ⟨le_rfl,zero_le_one⟩),?_,?_⟩
  · intro x hx
    exact (le_max_left _ _).trans ((le_abs_self (H x)).trans (hR x hx))
  · intro x hx
    change ‖h x*qInv x‖≤R
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb x hx)).trans
      ((le_max_right _ _).trans ((le_abs_self (H x)).trans (hR x hx)))

theorem crossoverArcBridgeAlternatingWord_eq_orderedWindingIntegral (n : ℕ) (T : ℝ) (m : ℤ)
    (reverse : Bool) (h : ℝ→ℂ) (hm : Measurable h) (hb : ∀ x∈Icc (0:ℝ) 1, ‖h x‖≤1)
    (f : P×P) :
    (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcBridgeAlternatingWord n m reverse h f) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n) 0 1,
        crossoverArcOrderedMarkedWindingWord T m reverse (crossoverArcBridgeMarkProduct reverse h) (t,f) := by
  let q (x : ℝ) := Complex.exp (crossoverArcBridgePhaseOnLine m f x)
  let p (x : ℝ) := h x*Complex.exp (-crossoverArcBridgePhaseOnLine m f x)
  let A := if reverse then p else q
  let B := if reverse then q else p
  obtain ⟨R,hR,hQ,hP⟩ := exists_crossoverArcBridgeFields_bound m h f hb
  have hField := continuous_crossoverArcBridgePhaseOnLine m f
  have hq : Measurable q := (Complex.continuous_exp.comp hField).measurable
  have hp : Measurable p := hm.mul (Complex.continuous_exp.comp hField.neg).measurable
  have hA : Measurable A := by cases reverse <;> first | exact hp | exact hq
  have hB : Measurable B := by cases reverse <;> first | exact hp | exact hq
  have hAn : ∀ x∈Icc (0:ℝ) 1, ‖A x‖≤R := by cases reverse <;> first | exact hP | exact hQ
  have hBn : ∀ x∈Icc (0:ℝ) 1, ‖B x‖≤R := by cases reverse <;> first | exact hP | exact hQ
  change (-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
    crossoverArcAlternatingIntegral (2*n) A B 1)=_
  rw [crossoverArcAlternatingIntegral_eq_orderedSampleProduct _ A B hA hB hR zero_le_one hAn hBn,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun t ↦ by
    have hEq : Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
        crossoverArcAlternatingSampleProduct (2*n) A B t =
        crossoverArcBridgeMarkProduct reverse h t*crossoverArcOrderedBridgeWindingWord T m reverse t f :=
      crossoverArcBridgeWindingWord_eq_phaseProduct T m reverse h t f
    change (-1:ℂ)^m*(Complex.exp _*crossoverArcAlternatingSampleProduct (2*n) A B t)=_
    rw [hEq]
    unfold crossoverArcOrderedMarkedWindingWord
    ring

theorem crossoverArcBridgeAlternatingCoefficient_eq_heat (n : ℕ) {T : ℝ≥0} (hT : 0<T)
    (reverse : Bool) (h : ℝ→ℂ) (hm : Measurable h) (hb : ∀ x∈Icc (0:ℝ) 1, ‖h x‖≤1) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    (∑' m : ℤ, ∫ f,(-1:ℂ)^m*(Complex.exp (-2*(Real.pi:ℂ)^2*(m:ℂ)^2/(T:ℂ))*
      crossoverArcBridgeAlternatingWord n m reverse h f) ∂μ) =
      ∫ t in crossoverArcOrderedTimeSimplex (2*n) 0 1, crossoverArcBridgeMarkProduct reverse h t*
        (crossoverArcCircleHeatValue T⁻¹ (1/2+crossoverArcOrderedBridgeSpan reverse t):ℂ) := by
  intro μ
  simp_rw [crossoverArcBridgeAlternatingWord_eq_orderedWindingIntegral n T _ reverse h hm hb]
  exact crossoverArcOrderedMarkedWindingWord_sum_integral_eq_heat hT reverse _
    (measurable_crossoverArcBridgeMarkProduct reverse h hm)
    (fun _ ht ↦ norm_crossoverArcBridgeMarkProduct_le_one reverse h hb ht)

end NHBandPoisson
