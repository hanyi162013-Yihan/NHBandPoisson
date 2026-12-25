module

public import NHBandPoisson.CrossoverBulkScalarPowerEnvelope

/-! A quadratic exponential moment on each tilted factor bounds the
retained scalar of the three-factor determinant. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "G" => ComplexUnitary (Fin (k+1))

private theorem mass_le_lintegral_of_ge_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω→ℝ≥0∞} (hf : ∀ x,1≤f x) {B : ℝ≥0∞}
    (h : (∫⁻ x,f x ∂μ)≤B) : μ univ≤B := by
  have h₁ : (∫⁻ _ : Ω,(1:ℝ≥0∞) ∂μ)≤(∫⁻ x,f x ∂μ) := lintegral_mono hf
  simpa only [lintegral_const,one_mul] using h₁.trans h

private theorem lintegral_exp_withDensity_exp_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω→ℝ) (hf : Measurable f) (hg : Measurable g) {B : ℝ≥0∞}
    (h : (∫⁻ x,ENNReal.ofReal (Real.exp (f x+g x)) ∂μ)≤B) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (g x))
      ∂μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (f x))))≤B := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hf.exp.ennreal_ofReal hg.exp.ennreal_ofReal]
  have heq x : ENNReal.ofReal (Real.exp (f x))*ENNReal.ofReal (Real.exp (g x))=
      ENNReal.ofReal (Real.exp (f x+g x)) := by
    rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simpa only [Pi.mul_apply,heq] using h

private theorem lintegral_withDensity_le_sq_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w f : Ω→ℝ≥0∞) (hw : Measurable w) (hf : Measurable f)
    {B C : ℝ≥0∞} (hb : (∫⁻ x,(w x)^2 ∂μ)≤B) (hc : (∫⁻ x,(f x)^2 ∂μ)≤C) :
    (∫⁻ x,f x ∂μ.withDensity w)≤B+C := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hf]
  have hPoint x : w x*f x≤(w x)^2+(f x)^2 := by
    rcases le_total (w x) (f x) with h|h
    · exact ((mul_le_mul' h le_rfl).trans_eq (by rw [sq])).trans le_add_self
    · exact ((mul_le_mul' le_rfl h).trans_eq (by rw [sq])).trans le_self_add
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left (hw.pow_const 2)]
  exact add_le_add hb hc

set_option maxHeartbeats 4200000 in
theorem crossoverBulkScalarTiltProduct_masses_and_powers
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (J→M)) (ν : Measure Ω) (κ : Measure (Fin l→X))
    (g : (J→M)→ℝ) (hg : Measurable g) (w : Ω→ℝ≥0∞) (hw : Measurable w)
    (Y : G→Ω→J→M) (hY : ∀ u,Measurable (Y u))
    (hInv : ∀ u x i,‖Y u x i‖=‖Y 1 x i‖)
    (A : G→Set ((J→M)×(Ω×(Fin l→X))))
    (f : G→((J→M)×(Ω×(Fin l→X)))→ℂ) {H : ℝ} (hH : 0≤H) (m : ℕ) (hm : 0<m)
    (hRad : ∀ u z,z∈A u → ∀ i,‖z.1 i-1‖≤1)
    (hEnv : ∀ u z,z∈A u → ‖f u z‖≤Real.exp (H*∑ i,(crossoverBulkPhysicalChartSize (k:=k)
      (ginibreFrameCloseCoordinates (k:=k+1) z.2.2) z.1 (Y u z.2.1) i)^2))
    {R B U P : ℝ≥0∞} (hR : R≠⊤) (hB : B≠⊤) (hU : U≠⊤) (hP : P≠⊤) :
    let K := (m:ℝ)*H
    let μ' := μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x)))
    let ν' := ν.withDensity w
    (∫⁻ x,ENNReal.ofReal (Real.exp (g x+(2*K)*ginibreWishartFieldClippedOperatorEnergy x)) ∂μ)≤R →
    (∫⁻ x,(w x)^2 ∂ν)≤B →
    (∫⁻ x,ENNReal.ofReal (Real.exp ((8*K)*∑ i,‖Y 1 x i‖^2)) ∂ν)≤U →
    (∫⁻ x,ENNReal.ofReal (Real.exp ((6*K)*ginibreFrameFieldEnergy
      (ginibreFrameCloseCoordinates (k:=k+1) x))) ∂κ)≤P →
    μ' univ≤R ∧ ν' univ≤B+U ∧ κ univ≤P ∧ ∀ u : G,
      (∫⁻ z,ENNReal.ofReal (‖(A u).indicator (f u) z‖^(2*m)) ∂μ'.prod (ν'.prod κ))≤2*(R*((B+U)*P)) := by
  intro K μ' ν' hRadM hw₂ hAngM hPosM
  have hK : 0≤K := mul_nonneg (Nat.cast_nonneg m) hH
  have hRM := lintegral_exp_withDensity_exp_le μ g
    (fun x ↦ (2*K)*ginibreWishartFieldClippedOperatorEnergy x)
    hg (measurable_ginibreWishartFieldClippedOperatorEnergy.const_mul _) hRadM
  let E (u : G) (x : Ω) := ∑ i,‖Y u x i‖^2
  let F (u : G) (x : Ω) := ENNReal.ofReal (Real.exp ((4*K)*E u x))
  have hUM (u : G) : (∫⁻ x,F u x ∂ν')≤B+U := by
    have hE : Measurable (E u) := Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp (hY u)).norm).pow_const 2
    have hF : Measurable (F u) := (hE.const_mul _).exp.ennreal_ofReal
    apply lintegral_withDensity_le_sq_sum ν w (F u) hw hF hw₂
    have h (x : Ω) : (F u x)^2=ENNReal.ofReal (Real.exp ((8*K)*E 1 x)) := by
      have heq : E u x=E 1 x := by simp only [E,hInv]
      change (ENNReal.ofReal (Real.exp ((4*K)*E u x)))^2=_
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,heq]
      congr 2
      push_cast
      ring
    simpa only [h,E] using hAngM
  have hmR : μ' univ≤R := mass_le_lintegral_of_ge_one μ'
    (fun x ↦ by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (by positivity : 0≤2*K) (ginibreWishartFieldClippedOperatorEnergy_nonneg x)))) hRM
  have hmU : ν' univ≤B+U := mass_le_lintegral_of_ge_one ν'
    (fun x ↦ by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (by positivity : 0≤4*K) (show 0≤E 1 x from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))) (hUM 1)
  have hmP : κ univ≤P := mass_le_lintegral_of_ge_one κ
    (fun x ↦ by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (by positivity : 0≤6*K) (ginibreFrameFieldEnergy_nonneg _)))) hPosM
  let : IsFiniteMeasure μ' := ⟨hmR.trans_lt hR.lt_top⟩
  let : IsFiniteMeasure ν' := ⟨hmU.trans_lt (ENNReal.add_ne_top.mpr ⟨hB,hU⟩).lt_top⟩
  let : IsFiniteMeasure κ := ⟨hmP.trans_lt hP.lt_top⟩
  exact ⟨hmR,hmU,hmP,fun u ↦ lintegral_crossoverBulkRetainedScalarFactor_even_pow_le
    μ' ν' κ (Y u) (hY u) (A u) (f u) hH m hm (hRad u) (hEnv u) hRM (hUM u) hPosM⟩

end NHBandPoisson
