module

public import NHBandPoisson.CrossoverCyclicInverseLp
public import NHBandPoisson.CrossoverCompactHeatQuadraticMoment

/-! Matrix-valued polynomial quadratic scores have an absolute
cyclic inverse-filter tail bound before any path-dependent conjugation. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem integrable_and_integral_norm_crossoverSourceScore_sub_le
    {Ω E G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : E→G) (hF : Continuous F)
    {m : ℕ} (hm : 0<m) {D : ℝ} (hD : 0≤D)
    (hLocal : ∀ x y,‖F x-F y‖≤D*(max ‖x‖ ‖y‖)^m*‖x-y‖)
    (X Y : Ω→E) {v w e : ℝ} (hv : 0≤v) (hw : 0≤w) (he : 0<e)
    (hX : MemLp X ((2*m:ℕ):ℝ≥0∞) μ) (hY : MemLp Y ((2*m:ℕ):ℝ≥0∞) μ)
    (hΔ : MemLp (X-Y) 2 μ)
    (hXN : eLpNorm X ((2*m:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal v)
    (hYN : eLpNorm Y ((2*m:ℕ):ℝ≥0∞) μ≤ENNReal.ofReal v)
    (hDN : eLpNorm (X-Y) 2 μ≤ENNReal.ofReal (w*e)) :
    Integrable (fun x ↦ F (X x)-F (Y x)) μ ∧
    (∫ x,‖F (X x)-F (Y x)‖ ∂μ)≤(D/2)*(w^2+2*v^(2*m))*e := by
  let g (x : Ω) := ‖(X-Y) x‖^2
  let a (x : Ω) := ‖X x‖^(2*m)
  let b (x : Ω) := ‖Y x‖^(2*m)
  let U (x : Ω) := (D/2)*(e⁻¹*g x+e*(a x+b x))
  have hg : Integrable g μ := hΔ.integrable_norm_pow two_ne_zero
  have ha : Integrable a μ := hX.integrable_norm_pow'
  have hb : Integrable b μ := hY.integrable_norm_pow'
  have hU : Integrable U μ := ((hg.const_mul _).add ((ha.add hb).const_mul _)).const_mul _
  have hGu : (∫ x,g x ∂μ)≤(w*e)^2 :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by decide : 0<(2:ℕ)) (by positivity) hΔ hDN
  have hA : (∫ x,a x ∂μ)≤v^(2*m) :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by omega) hv hX hXN
  have hB : (∫ x,b x ∂μ)≤v^(2*m) :=
    integral_norm_pow_le_of_eLpNorm_le_ofReal μ (by omega) hv hY hYN
  have hPoint (x : Ω) : ‖F (X x)-F (Y x)‖≤U x := by
    let s := (max ‖X x‖ ‖Y x‖)^m
    let d := ‖(X-Y) x‖
    have hs : s^2≤a x+b x := by
      dsimp only [s,a,b]
      rw [← pow_mul, Nat.mul_comm m 2]
      rcases le_total ‖X x‖ ‖Y x‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    have hYoung : 2*s*d≤e⁻¹*d^2+e*s^2 := by
      apply le_of_mul_le_mul_right _ he
      calc
        (2*s*d)*e ≤ d^2+(e*s)^2 := by nlinarith only [sq_nonneg (d-e*s)]
        _ = (e⁻¹*d^2+e*s^2)*e := by field_simp
    calc
      _ ≤ D*s*d := hLocal _ _
      _ = (D/2)*(2*s*d) := by ring
      _ ≤ (D/2)*(e⁻¹*d^2+e*s^2) := mul_le_mul_of_nonneg_left hYoung (by positivity)
      _ ≤ U x := by
        dsimp only [U,g,d]
        gcongr
  have hS : AEStronglyMeasurable (fun x ↦ F (X x)-F (Y x)) μ :=
    (hF.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
      (hF.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hI : Integrable (fun x ↦ F (X x)-F (Y x)) μ :=
    hU.mono' hS (ae_of_all _ hPoint)
  refine ⟨hI, (integral_mono (hI.norm) hU hPoint).trans ?_⟩
  change (∫ x,(D/2)*(e⁻¹*g x+e*(a x+b x)) ∂μ)≤_
  have hAB : Integrable (fun x ↦ e*(a x+b x)) μ := (ha.add hb).const_mul e
  rw [integral_const_mul,integral_add (hg.const_mul _) hAB,
    integral_const_mul,integral_const_mul,integral_add ha hb]
  calc
    _ ≤ (D/2)*(e⁻¹*(w*e)^2+e*(v^(2*m)+v^(2*m))) := by gcongr
    _ = _ := by field_simp; ring

theorem integrable_and_integral_crossoverSourceCyclicScoreTail_le
    {Ω J E G : Type*} [MeasurableSpace Ω] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    (μ : Measure Ω) [IsFiniteMeasure μ] (prev : J → J)
    (F : E → G) (hF : Continuous F) {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 ≤ D)
    (hLocal : ∀ x y, ‖F x - F y‖ ≤ D * (max ‖x‖ ‖y‖)^m * ‖x - y‖)
    (z : J → Ω → E) {v : ℝ} (hv : 0 ≤ v)
    (hMom : ∀ p ∈ ({2, ((2 * m : ℕ) : ℝ≥0∞)} : Finset ℝ≥0∞), ∀ i,
      MemLp (z i) p μ ∧ eLpNorm (z i) p μ ≤ ENNReal.ofReal v)
    {a b r : ℝ} (hb : 1 / 2 ≤ b) (hr₀ : 0 < r) (ha : |-a / b| ≤ r) (hr : r < 1)
    {K N : ℕ} (hN : 0 < N) (hKN : K ≤ N) (s : ℝ) :
    let X (i : J) (x : Ω) := ginibreCyclicLinearFilterInverse prev a b N (fun j ↦ z j x) i
    let Y (i : J) (x : Ω) := b⁻¹ • ginibreCyclicGeometricSum prev (-a / b) K (fun j ↦ z j x) i
    let R (x : Ω) := |s| * ∑ i, ‖F (X i x) - F (Y i x)‖
    let B := 2 * v / (1 - r)^2
    Integrable R μ ∧
      (∫ x, R x ∂μ) ≤ (|s| * (Fintype.card J : ℝ)) * (D / 2) * ((2 * B)^2 + 2 * B^(2 * m)) * r^K := by
  intro X Y R B
  let f (i : J) (x : Ω) := ‖F (X i x) - F (Y i x)‖
  let C := (D / 2) * ((2 * B)^2 + 2 * B^(2 * m)) * r^K
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : (1 : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hBound (i : J) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) ≤ C := by
    have h₂ := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      prev z hv (hMom 2 (by simp)) hb ha hr hN hKN i
    have hₘ := memLp_and_eLpNorm_crossoverCyclicInverse_tail_le μ hP
      prev z hv (hMom _ (by simp)) hb ha hr hN hKN i
    obtain ⟨hI, hV⟩ := integrable_and_integral_norm_crossoverSourceScore_sub_le μ F hF hm hD hLocal
      (X i) (Y i) hB (show 0 ≤ 2 * B by positivity) (pow_pos hr₀ K)
      hₘ.1.1 hₘ.2.1.1 h₂.2.2.1 hₘ.1.2 hₘ.2.1.2 h₂.2.2.2
    exact ⟨hI.norm, hV⟩
  have hSum : Integrable (fun x ↦ ∑ i, f i x) μ :=
    integrable_finsetSum _ (fun i _ ↦ (hBound i).1)
  refine ⟨hSum.const_mul _, ?_⟩
  change (∫ x, |s| * ∑ i, f i x ∂μ) ≤ _
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ (hBound i).1)]
  calc
    _ ≤ |s| * ∑ _i : J, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hBound i).2) (abs_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

end NHBandPoisson
