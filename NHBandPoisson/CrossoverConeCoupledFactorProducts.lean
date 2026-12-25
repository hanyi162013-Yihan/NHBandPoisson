module

public import NHBandPoisson.CrossoverConeFactorProductClipping

/-! Paired increments couple the exact convolution powers. One-step
energy and error estimates propagate through the resulting paired product. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]

local instance (k : ℕ) : MeasurableMul₂ M[k] := ⟨measurable_crossoverConeMatrixProduct k⟩
local instance (k : ℕ) : MeasurableMul₂ Z[k] := ⟨by
  have h₁ : Measurable (fun p : Z[k] × Z[k] ↦ p.1.1 * p.2.1) :=
    measurable_mul.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun p : Z[k] × Z[k] ↦ p.1.2 * p.2.2) :=
    measurable_mul.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  exact h₁.prodMk h₂⟩

def crossoverConeCoupledFactorProductLaw {k : ℕ} (ν : ProbabilityMeasure Z[k]) :
    ℕ → ProbabilityMeasure Z[k]
  | 0 => diracProba 1
  | n+1 => ⟨(crossoverConeCoupledFactorProductLaw ν n : Measure Z[k]) ∗ₘ (ν : Measure Z[k]),inferInstance⟩

theorem map_crossoverConeCoupledFactorProductLaw_hom {k : ℕ} (ν : ProbabilityMeasure Z[k])
    (L : Z[k] →* M[k]) (hL : Measurable L) (n : ℕ) :
    (crossoverConeCoupledFactorProductLaw ν n).map L = crossoverConeFactorProductLaw (ν.map L) n := by
  induction n with
  | zero =>
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac 1).map L = Measure.dirac 1
    rw [Measure.map_dirac' hL,map_one]
  | succ n ih =>
    apply ProbabilityMeasure.toMeasure_injective
    change ((crossoverConeCoupledFactorProductLaw ν n : Measure Z[k]) ∗ₘ (ν : Measure Z[k])).map L =
      (crossoverConeFactorProductLaw (ν.map L) n : Measure M[k]) ∗ₘ ((ν.map L : ProbabilityMeasure M[k]) : Measure M[k])
    rw [Measure.map_mconv_monoidHom L hL]
    exact congrArg (fun π : ProbabilityMeasure M[k] ↦ (π : Measure M[k]) ∗ₘ (ν.map L : Measure M[k])) ih

theorem map_fst_crossoverConeCoupledFactorProductLaw {k : ℕ} (ν : ProbabilityMeasure Z[k]) (n : ℕ) :
    (crossoverConeCoupledFactorProductLaw ν n).map Prod.fst = crossoverConeFactorProductLaw (ν.map Prod.fst) n :=
  map_crossoverConeCoupledFactorProductLaw_hom ν (MonoidHom.fst _ _) measurable_fst n

theorem map_snd_crossoverConeCoupledFactorProductLaw {k : ℕ} (ν : ProbabilityMeasure Z[k]) (n : ℕ) :
    (crossoverConeCoupledFactorProductLaw ν n).map Prod.snd = crossoverConeFactorProductLaw (ν.map Prod.snd) n :=
  map_crossoverConeCoupledFactorProductLaw_hom ν (MonoidHom.snd _ _) measurable_snd n

private theorem lintegral_crossoverConeCoupledFactorProductLaw_succ {k : ℕ}
    (ν : ProbabilityMeasure Z[k]) (f : Z[k] → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    (∫⁻ q, f q ∂(crossoverConeCoupledFactorProductLaw ν (n+1) : Measure Z[k])) =
      ∫⁻ p, (∫⁻ b, f (p*b) ∂(ν : Measure Z[k]))
        ∂(crossoverConeCoupledFactorProductLaw ν n : Measure Z[k]) :=
  Measure.lintegral_mconv hf

set_option maxHeartbeats 1900000 in
theorem lintegral_crossoverConeCoupledFactorProductLaw_error_le {k : ℕ}
    (ν : ProbabilityMeasure Z[k]) (e b : Z[k] → ℝ≥0∞) (he : Measurable e) (hb : Measurable b)
    (L δ : ℝ≥0∞) (hL : 1 ≤ L)
    (hE : ∀ p, (∫⁻ q, e (p*q) ∂(ν : Measure Z[k])) ≤ L*e p+δ*b p)
    (hB : ∀ p, (∫⁻ q, b (p*q) ∂(ν : Measure Z[k])) ≤ L*b p) (n : ℕ) :
    (∫⁻ p, e p ∂(crossoverConeCoupledFactorProductLaw ν n : Measure Z[k])) ≤
      L^n*(e 1+(n:ℝ≥0∞)*δ*b 1) := by
  let P (m : ℕ) := (crossoverConeCoupledFactorProductLaw ν m : Measure Z[k])
  have hE' (m : ℕ) : (∫⁻ p, e p ∂P (m+1)) ≤ L*(∫⁻ p, e p ∂P m)+δ*(∫⁻ p, b p ∂P m) := by
    rw [lintegral_crossoverConeCoupledFactorProductLaw_succ ν e he]
    refine (lintegral_mono hE).trans_eq ?_
    have hM : Measurable (fun p : Z[k] ↦ L*e p) := measurable_const.mul he
    rw [lintegral_add_left hM,lintegral_const_mul _ he,lintegral_const_mul _ hb]
  have hB' (m : ℕ) : (∫⁻ p, b p ∂P (m+1)) ≤ L*(∫⁻ p, b p ∂P m) := by
    rw [lintegral_crossoverConeCoupledFactorProductLaw_succ ν b hb]
    exact (lintegral_mono hB).trans_eq (lintegral_const_mul _ hb)
  have hBase (f : Z[k] → ℝ≥0∞) (hf : Measurable f) : (∫⁻ p, f p ∂P 0) = f 1 :=
    lintegral_dirac' _ hf
  have hPow : ∀ m : ℕ, (∫⁻ p, b p ∂P m) ≤ L^m*b 1 := by
    intro m
    induction m with
    | zero => rw [hBase b hb,pow_zero,one_mul]
    | succ m ih =>
      exact (hB' m).trans ((by gcongr : L*(∫⁻ p, b p ∂P m) ≤ L*(L^m*b 1)).trans_eq (by
        rw [pow_succ',mul_assoc]))
  change (∫⁻ p, e p ∂P n) ≤ _
  induction n with
  | zero => simp only [hBase e he,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ m ih =>
    have hPush : δ*(L^m*b 1) ≤ L^(m+1)*(δ*b 1) := by
      calc
        _ ≤ L*(δ*(L^m*b 1)) := by
          nth_rw 1 [← one_mul (δ*(L^m*b 1))]
          gcongr
        _ = _ := by rw [pow_succ']; ac_rfl
    calc
      _ ≤ L*(∫⁻ p, e p ∂P m)+δ*(∫⁻ p, b p ∂P m) := hE' m
      _ ≤ L*(L^m*(e 1+(m:ℝ≥0∞)*δ*b 1))+δ*(L^m*b 1) := by gcongr; exact hPow m
      _ ≤ L*(L^m*(e 1+(m:ℝ≥0∞)*δ*b 1))+L^(m+1)*(δ*b 1) := by gcongr
      _ = _ := by rw [Nat.cast_succ,pow_succ']; ring

end NHBandPoisson
