module

public import NHBandPoisson.CrossoverSchurPinBulkLimit
public import NHBandPoisson.NormalizedPositiveDensityLimit

/-! Normalizing the two conditional upper-pin densities preserves their
total variation convergence. The resulting error is bounded by two
uniformly in the random frame. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "X" => C(unitInterval, Fin 2 → ℝ) × C(unitInterval, Fin 2 → Fin 2 → ℂ)
local notation "U[" l "]" => (GinibreHermitianComponent 2 → RingIncrements (l+1))

def crossoverSchurPinLaw (E : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (Real.exp (-E u)/(∫ v, Real.exp (-E v))))

def CrossoverSchurPinHasSquare (E : ℂ → ℝ) :=
  ∃ p > 0, ∃ (c : ℝ) (d : ℂ), ∀ u, E u = c+p*Complex.normSq (u+d)

theorem crossoverSchurPinHasSquare.regular {E : ℂ → ℝ} (h : CrossoverSchurPinHasSquare E) :
    Measurable (fun u ↦ Real.exp (-E u)) ∧ Integrable (fun u ↦ Real.exp (-E u)) := by
  obtain ⟨p,hp,c,d,hh⟩ := h
  constructor
  · simp_rw [hh]
    fun_prop
  · by_contra hn
    have hi := integral_undef hn
    rw [integral_exp_neg_schurPin_of_square hp c d E hh] at hi
    exact (mul_pos (Real.exp_pos _) (div_pos Real.pi_pos hp)).ne' hi

private theorem tvDist_pinLaw_le {E G : ℂ → ℝ} (hE : CrossoverSchurPinHasSquare E) (hG : CrossoverSchurPinHasSquare G) :
    tvDist (crossoverSchurPinLaw E) (crossoverSchurPinLaw G) ≤ 2 ∧
    tvDist (crossoverSchurPinLaw E) (crossoverSchurPinLaw G) ≤
      2*(∫ u, |Real.exp (-E u)-Real.exp (-G u)|)/(∫ u, Real.exp (-G u)) := by
  have h₁ := crossoverSchurPinHasSquare.regular hE
  have h₂ := crossoverSchurPinHasSquare.regular hG
  let P := normalizedPositiveDensityLaw volume _ h₁.1 h₁.2 (fun _ ↦ Real.exp_pos _)
  let Q := normalizedPositiveDensityLaw volume _ h₂.1 h₂.2 (fun _ ↦ Real.exp_pos _)
  change tvDist (P : Measure ℂ) (Q : Measure ℂ) ≤ 2 ∧ _
  refine ⟨tvDist_le_add.trans (by simp; norm_num),?_⟩
  exact tvDist_normalizedPositiveDensityLaw_le volume h₁.1 h₂.1 h₁.2 h₂.2
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)

theorem crossoverSchurPinHasSquare_continuum (z w : ℂ) (x : X) :
    CrossoverSchurPinHasSquare (fun u ↦ crossoverSourcePositiveContinuumCost !![z,u;0,w] x) := by
  obtain ⟨A,m,V,hA,_,h,_⟩ := exists_integral_crossoverSourcePositiveContinuumWeight_rankTwo x
  exact ⟨A,hA,_,_,h z w⟩

theorem crossoverSchurPinHasSquare_bulk {l : ℕ} {W : ℝ} (hW : 0 < W) (s z w : ℂ) (v : U[l]) :
    CrossoverSchurPinHasSquare (fun u ↦ -crossoverSourcePositiveShiftedExponent W s !![z,u;0,w] v) := by
  obtain ⟨p,α,β,hp,h⟩ := exists_crossoverRankTwo_bulkPin_gaussian hW v
  let d := α*w-β*z+(α-β)*(Real.sqrt (W*(l+1:ℝ))*s)
  refine ⟨p,hp,-crossoverSourcePositiveShiftedExponent W s !![z,-d;0,w] v,d,fun u ↦ ?_⟩
  linarith only [(h s z w).1 u]

def crossoverSchurPinPathMass (z w : ℂ) (x : X) : ℝ :=
  ∫ u : ℂ, Real.exp (-crossoverSourcePositiveContinuumCost !![z,u;0,w] x)

theorem crossoverSchurPinPathMass_pos (z w : ℂ) (x : X) : 0 < crossoverSchurPinPathMass z w x := by
  obtain ⟨p,hp,c,d,h⟩ := crossoverSchurPinHasSquare_continuum z w x
  unfold crossoverSchurPinPathMass
  rw [integral_exp_neg_schurPin_of_square hp c d _ h]
  exact mul_pos (Real.exp_pos _) (div_pos Real.pi_pos hp)

theorem continuous_crossoverSchurPinPathMass (z w : ℂ) : Continuous (crossoverSchurPinPathMass z w) := by
  let v (x : X) i := crossoverSourcePositiveContinuumCost !![z,crossoverSchurPinProbe i;0,w] x
  let k (x : X) := crossoverSchurPinCoefficients (v x)
  have hk : Continuous k := continuous_crossoverSchurPinCoefficients.comp (continuous_pi fun i ↦
    continuous_crossoverSourcePositiveContinuumCost !![z,crossoverSchurPinProbe i;0,w])
  have heq (x : X) : 0 < k x 3 ∧ crossoverSchurPinPathMass z w x =
      Real.exp (-k x 0+((k x 1)^2+(k x 2)^2)/(4*k x 3)) * (Real.pi/k x 3) := by
    obtain ⟨p,hp,c,d,h⟩ := crossoverSchurPinHasSquare_continuum z w x
    let E := fun u : ℂ ↦ crossoverSourcePositiveContinuumCost !![z,u;0,w] x
    have hv : v x = E ∘ crossoverSchurPinProbe := rfl
    change 0 < crossoverSchurPinCoefficients (v x) 3 ∧ _
    rw [hv,(crossoverSchurPinForm_of_square E c p d h 0).2]
    refine ⟨hp,?_⟩
    unfold crossoverSchurPinPathMass
    rw [integral_exp_neg_schurPin_of_square hp c d _ h]
    simp only [k,hv,crossoverSchurPinCoefficients,crossoverSchurPinProbe,Function.comp_apply,E]
    simp [h,Complex.normSq_apply]
    congr 2 <;> field_simp [hp.ne'] <;> ring_nf
    field_simp [hp.ne']
    ring
  simp_rw [funext (fun x ↦ (heq x).2)]
  have hkp (x : X) : k x 3 ≠ 0 := (heq x).1.ne'
  have hki (i : Fin 4) : Continuous (fun x ↦ k x i) := (continuous_apply i).comp hk
  have hden : Continuous (fun x ↦ ((k x 1)^2+(k x 2)^2)/(4*k x 3)) :=
    (((hki 1).pow 2).add ((hki 2).pow 2)).div ((hki 3).const_mul 4) (fun x ↦ mul_ne_zero (by norm_num) (hkp x))
  exact (((hki 0).neg.add hden).rexp).mul (continuous_const.div (hki 3) hkp)

def crossoverRankTwoConditionalPinTV {l : ℕ} (W : ℝ) (s z : ℂ) (v : U[l]) : ℝ :=
  tvDist (crossoverSchurPinLaw (fun u ↦ -crossoverSourcePositiveShiftedExponent W s !![z,u;0,-z] v))
    (crossoverSchurPinLaw (fun u ↦ crossoverSourcePositiveContinuumCost !![z,u;0,-z] (crossoverClosedTangentStatePath 2 l v)))

theorem crossoverRankTwoConditionalPinTV_bounds {l : ℕ} {W : ℝ} (hW : 0 < W) (s z : ℂ) (v : U[l]) :
    0 ≤ crossoverRankTwoConditionalPinTV W s z v ∧ crossoverRankTwoConditionalPinTV W s z v ≤ 2 ∧
      crossoverRankTwoConditionalPinTV W s z v ≤ 2*crossoverRankTwoBulkPinError W 0 s z v /
        crossoverSchurPinPathMass z (-z) (crossoverClosedTangentStatePath 2 l v) := by
  refine ⟨tvDist_nonneg,?_⟩
  have h := tvDist_pinLaw_le (crossoverSchurPinHasSquare_bulk hW s z (-z) v)
    (crossoverSchurPinHasSquare_continuum z (-z) (crossoverClosedTangentStatePath 2 l v))
  simpa only [crossoverRankTwoConditionalPinTV,crossoverRankTwoBulkPinError,zero_mul,Real.exp_zero,
    one_mul,neg_neg,crossoverSchurPinPathMass] using h

end NHBandPoisson
