module

public import NHBandPoisson.GinibreFrameNormalizedQuartic
public import NHBandPoisson.UniformPowerIntegralBounds

/-! The actual closed frame energy has moments of order L/W and bounded
exponential moments on the retained positive-frame chart. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k n : ℕ}
local notation "U" => (GinibreHermitianComponent (k+1) → RingIncrements (n+1))
local notation "X" => HermitianMatrixCoordinates (k+1)

def ginibreFrameFieldEnergy (y : Fin (n+1) → X) : ℝ :=
  ∑ i, ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (y i))

theorem ginibreFrameFieldEnergy_nonneg (y : Fin (n+1) → X) : 0≤ginibreFrameFieldEnergy y :=
  Finset.sum_nonneg fun _ _ ↦ ginibreComplexFrobeniusSq_nonneg _

theorem measurable_ginibreFrameFieldEnergy : Measurable (ginibreFrameFieldEnergy (k:=k) (n:=n)) := by
  unfold ginibreFrameFieldEnergy
  simp_rw [ginibreHermitianFrobeniusSq_eq_component]
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro p _
  have h := (ginibreHermitianTangentComponentLinear (k:=k+1) p).toContinuousLinearMap.continuous
  exact (h.measurable.comp (measurable_pi_apply i)).pow_const 2

theorem ginibreFrameFieldEnergy_le_quartic (y : Fin (n+1) → X) {W : ℝ} (hW : 0<W) :
    ginibreFrameFieldEnergy y≤(n+1:ℝ)/W+W*ginibreFrameFieldQuartic y := by
  have aux (u : ℝ) : u≤W⁻¹+W*u^2 := by
    have h : u*W≤1+(W*u)^2 := by nlinarith only [sq_nonneg (W*u-1/2)]
    refine ((le_div_iff₀ hW).mpr h).trans_eq ?_
    field_simp
  unfold ginibreFrameFieldEnergy ginibreFrameFieldQuartic
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    aux (ginibreComplexFrobeniusSq (hermitianMatrixOfCoordinates (y i)))
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Finset.mul_sum,div_eq_mul_inv] using h

theorem exists_lintegral_ginibreFrameRetained_energy_exp_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {A : ℝ} (hA : 0≤A) :
    ∃ W₀ : ℕ, ∃ η ε₀ C : ℝ, 0<η ∧ 0<ε₀ ∧ 0<C ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W → ((n+1:ℝ)/W)≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x in ginibreFrameClippingBox ε,
          ENNReal.ofReal (Real.exp (A*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤ENNReal.ofReal C := by
  obtain ⟨W₀,t,ε₀,B,ht,hε,hB,hQuartic⟩ := exists_lintegral_ginibreFrameNormalizedClosedQuartic_exp_le hδ hδ' k hA
  refine ⟨W₀,min t 1,ε₀,Real.exp A*B,lt_min ht zero_lt_one,hε,by positivity,?_⟩
  intro n W hL hW₀ hW hh q ε hq hBulk hε₀ hCut
  let f (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    ENNReal.ofReal (Real.exp (A*W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)))
  have hf : Measurable f := (Real.measurable_exp.comp ((measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul _)).ennreal_ofReal
  refine (lintegral_mono (g:=fun x ↦ ENNReal.ofReal (Real.exp A)*f x) ?_).trans ?_
  · intro x
    change ENNReal.ofReal (Real.exp (A*ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)))≤
      ENNReal.ofReal (Real.exp A)*f x
    unfold f
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x)
      (show 0<(W:ℝ) by exact_mod_cast hW)
    calc
      _ ≤ A*((n+1:ℝ)/W+W*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)) :=
        mul_le_mul_of_nonneg_left h hA
      _ ≤ _ := by
        rw [mul_add,← mul_assoc]
        exact add_le_add (mul_le_of_le_one_right hA (hh.trans (min_le_right _ _))) le_rfl
  · rw [lintegral_const_mul _ hf,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul' le_rfl (hQuartic hL hW₀ hW (hh.trans (min_le_left _ _)) hq hBulk hε₀ hCut)

theorem exists_lintegral_ginibreFrameRetained_energy_pow_le
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k p : ℕ) :
    ∃ W₀ : ℕ, ∃ η ε₀ C : ℝ, 0<η ∧ 0<ε₀ ∧ 0<C ∧
      ∀ {n W : ℕ}, 3≤n+1 → W₀≤W → 0<W → ((n+1:ℝ)/W)≤η →
        ∀ {q ε : ℝ}, 0≤q → q≤1-δ → 0<ε → ε≤ε₀ →
        (∫⁻ x in ginibreFrameClippingBox ε,
          ENNReal.ofReal ((ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x))^(p+1))
            ∂ginibreFrameNormalizedTrueTangentMeasure k n W q)≤ENNReal.ofReal (C*((n+1:ℝ)/W)^(p+1)) := by
  obtain ⟨W₁,t,ht,hMass⟩ := exists_ginibreFrameTrueTangentMeasure_univ_bounds hδ hδ' k
  obtain ⟨W₂,u,ε₀,B,hu,hε,hB,hQuartic⟩ := exists_lintegral_ginibreFrameNormalizedClosedQuartic_scaled_pow_le hδ hδ' k p
  let b : ℝ := (2:ℝ)^(p+1)
  refine ⟨max W₁ W₂,min t u,ε₀,b*(1+B),lt_min ht hu,hε,by unfold b; positivity,?_⟩
  intro n W hL hW₀ hW hh q ε hq hBulk hε₀ hCut
  let μ := ginibreFrameNormalizedTrueTangentMeasure k n W q
  let R := ginibreFrameClippingBox (k:=k) (n:=n) ε
  let h := (n+1:ℝ)/W
  let Q (x : GinibreHermitianComponent (k+1) → RingIncrements (n+1)) :=
    (W:ℝ)*ginibreFrameFieldQuartic (ginibreFrameClosedTangentField x)
  have hP := hMass hL ((le_max_left _ _).trans hW₀) hW (hh.trans (min_le_left _ _)) hq hBulk
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_ginibreFrameNormalizedTrueTangentMeasure
    (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le hP.1)) hP.2
  have hQ₀ : Measurable Q := (measurable_ginibreFrameFieldQuartic.comp
    measurable_ginibreFrameClosedTangentField).const_mul (W:ℝ)
  have hQ : Measurable (fun x ↦ ENNReal.ofReal ((Q x)^(p+1))) := (hQ₀.pow_const (p+1)).ennreal_ofReal
  have hH : 0≤h := by unfold h; positivity
  have hUpper : (∫⁻ x in R, ENNReal.ofReal ((Q x)^(p+1)) ∂μ)≤ENNReal.ofReal (B*h^(p+1)) :=
    hQuartic hL ((le_max_right _ _).trans hW₀) hW (hh.trans (min_le_right _ _)) hq hBulk hε₀ hCut
  let a := ENNReal.ofReal (h^(p+1))
  have hA : (∫⁻ _ in R, a ∂μ)≤a := by
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' (prob_le_one : μ R≤1)
  calc
    _ ≤ ∫⁻ x in R, ENNReal.ofReal b*(a+ENNReal.ofReal ((Q x)^(p+1))) ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)^(p+1))≤
        ENNReal.ofReal b*(a+ENNReal.ofReal (Q x^(p+1)))
      have hPos : 0≤Q x := mul_nonneg (Nat.cast_nonneg _) (ginibreFrameFieldQuartic_nonneg _)
      have hE := ginibreFrameFieldEnergy_le_quartic (ginibreFrameClosedTangentField x)
        (show 0<(W:ℝ) by exact_mod_cast hW)
      unfold a b
      rw [← ENNReal.ofReal_add (pow_nonneg hH _) (pow_nonneg hPos _),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (pow_le_pow_left₀ (ginibreFrameFieldEnergy_nonneg _) hE _).trans ?_
      simpa only [abs_of_nonneg hH,abs_of_nonneg hPos,abs_of_nonneg (add_nonneg hH hPos)] using
        UniformPowerIntegralBounds.abs_add_pow_le h (Q x) (p+1)
    _ ≤ _ := by
      have hSum : Measurable (fun x ↦ a+ENNReal.ofReal (Q x^(p+1))) := measurable_const.add hQ
      rw [lintegral_const_mul _ hSum,lintegral_add_left measurable_const,mul_assoc b,
        ENNReal.ofReal_mul (show 0≤b by unfold b; positivity)]
      apply mul_le_mul' le_rfl
      refine (add_le_add hA hUpper).trans_eq ?_
      unfold a
      rw [← ENNReal.ofReal_add (pow_nonneg hH _) (mul_nonneg hB.le (pow_nonneg hH _))]
      congr 1
      ring

end NHBandPoisson
