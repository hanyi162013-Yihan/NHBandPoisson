module

public import NHBandPoisson.GibbsLocalMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A normalized superposition of the three-coordinate phase bounds
has a dimension-independent second moment. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem sq_weightedSum_le_weightedSq {I : Type*} [Fintype I]
    (a v : I → ℝ) (ha : ∀ i, 0≤a i) (hA : ∑ i, a i=1) :
    (∑ i, a i*v i)^2≤∑ i, a i*(v i)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun i ↦ a i*v i) (f := a) (g := fun i ↦ a i*(v i)^2)
    (fun i _ ↦ ha i) (fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _))
    (fun i _ ↦ le_of_eq (by ring))
  rwa [hA,one_mul] at h

theorem sq_localOverlapEnvelope_le (r : ℕ) {C : ℝ} (hC : 0≤C)
    (b : Fin 3 → ℝ) (hb : ∀ i, 0≤b i) :
    (b 0*(1+C*(∑ i, b i))^r)^2≤(1+3*C)^(2*r)*(∑ i, (1+b i)^(2*r+2)) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hS : (∑ i, b i)≤3*b k :=
    (Finset.sum_le_sum (fun i hi ↦ hk i hi)).trans_eq (by simp)
  have hB : 1+C*(∑ i, b i)≤(1+3*C)*(1+b k) := by
    calc
      _ ≤ 1+C*(3*b k) := by gcongr
      _ ≤ _ := by nlinarith [hb k]
  have hb₀ : 0≤1+b k := by linarith [hb k]
  have hC₀ : 0≤1+3*C := by positivity
  have hBase₀ : 0≤1+C*(∑ i, b i) := by
    have : 0≤∑ i, b i := Finset.sum_nonneg (fun i _ ↦ hb i)
    positivity
  have hCross : b 0*(1+C*(∑ i, b i))^r≤(1+b k)*((1+3*C)*(1+b k))^r :=
    mul_le_mul ((hk 0 (Finset.mem_univ _)).trans (by linarith))
      (pow_le_pow_left₀ hBase₀ hB _) (pow_nonneg hBase₀ _) hb₀
  have hSum : (1+b k)^(2*r+2)≤∑ i, (1+b i)^(2*r+2) :=
    Finset.single_le_sum (f := fun i ↦ (1+b i)^(2*r+2))
      (fun i _ ↦ pow_nonneg (by linarith [hb i]) _) (Finset.mem_univ k)
  calc
    _ ≤ ((1+b k)*((1+3*C)*(1+b k))^r)^2 :=
      pow_le_pow_left₀ (mul_nonneg (hb 0) (pow_nonneg hBase₀ _)) hCross _
    _ = (1+3*C)^(2*r)*(1+b k)^(2*r+2) := by
      rw [show 2*r=r*2 by omega]
      simp only [mul_pow,pow_add,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (pow_nonneg hC₀ _)

theorem one_add_pow_le_mul_exp (k : ℕ) {τ y : ℝ} (hτ : 0<τ) (hy : 0≤y) :
    (1+y)^k≤((k.factorial:ℝ)/τ^k*Real.exp τ)*Real.exp (τ*y) := by
  have h := Real.pow_div_factorial_le_exp (τ*(1+y)) (by positivity) k
  rw [mul_pow,show τ*(1+y)=τ+τ*y by ring,Real.exp_add] at h
  have hfac : 0<(k.factorial:ℝ) := by positivity
  have hp : 0<τ^k := pow_pos hτ _
  have h' := (div_le_iff₀ hfac).mp h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  linear_combination h'

theorem lintegral_sq_localOverlapEnvelope_le {X I J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F)
    (G : I → X → ℝ) (hG : ∀ i x, 0≤G i x) (hGM : ∀ i, Measurable (G i))
    (a : J → ℝ) (ha : ∀ j, 0≤a j) (hA : ∑ j, a j=1)
    (ι : J → Fin 3 → I) (r : ℕ) {C τ : ℝ} (hC : 0≤C) (hτ : 0<τ) (K : ℝ≥0∞)
    (hI : ∀ i, (∫⁻ x, F x*ENNReal.ofReal (Real.exp (τ*G i x)) ∂μ)≤K*(∫⁻ x, F x ∂μ)) :
    let V (j : J) (x : X) := G (ι j 0) x*(1+C*(∑ l, G (ι j l) x))^r
    let B := ENNReal.ofReal ((1+3*C)^(2*r)*(((2*r+2).factorial:ℝ)/τ^(2*r+2)*Real.exp τ))
    (∫⁻ x, F x*ENNReal.ofReal ((∑ j, a j*V j x)^2) ∂μ)≤(B*(3*K))*(∫⁻ x, F x ∂μ) := by
  intro V B
  let p := 2*r+2
  let D := (1+3*C)^(2*r)*((p.factorial:ℝ)/τ^p*Real.exp τ)
  let H (j : J) (l : Fin 3) (x : X) :=
    ENNReal.ofReal (a j)*(B*(F x*ENNReal.ofReal (Real.exp (τ*G (ι j l) x))))
  have hPt (j : J) (x : X) : (V j x)^2≤D*(∑ l, Real.exp (τ*G (ι j l) x)) := by
    refine (sq_localOverlapEnvelope_le r hC _ (fun l ↦ hG (ι j l) x)).trans ?_
    unfold D
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ ↦ one_add_pow_le_mul_exp p hτ (hG (ι j l) x))
  have hPoint (x : X) :
      F x*ENNReal.ofReal ((∑ j, a j*V j x)^2)≤∑ j, ∑ l, H j l x := by
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (sq_weightedSum_le_weightedSq a (fun j ↦ V j x) ha hA)) zero_le |>.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (ha j) (sq_nonneg _)),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [ENNReal.ofReal_mul (ha j)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hPt j x))
      zero_le) zero_le |>.trans_eq ?_
    rw [ENNReal.ofReal_mul (show 0≤D by dsimp [D]; positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change F x*(ENNReal.ofReal (a j)*(B*ENNReal.ofReal (Real.exp (τ*G (ι j l) x))))=_
    dsimp only [H]
    ring
  have hHM (j l) : Measurable (H j l) :=
    measurable_const.mul (measurable_const.mul (hF.mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hGM (ι j l)))))))
  have hInt (j l) : (∫⁻ x, H j l x ∂μ)≤ENNReal.ofReal (a j)*(B*(K*(∫⁻ x, F x ∂μ))) := by
    unfold H
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hI (ι j l)
  calc
    _ ≤ ∫⁻ x, ∑ j, ∑ l, H j l x ∂μ := lintegral_mono hPoint
    _ = ∑ j, ∑ l, ∫⁻ x, H j l x ∂μ := by
      rw [lintegral_finsetSum (f := fun j x ↦ ∑ l, H j l x) _ (fun j _ ↦ Finset.measurable_sum _ (fun l _ ↦ hHM j l))]
      exact Finset.sum_congr rfl (fun j _ ↦ lintegral_finsetSum (f := fun l x ↦ H j l x) _
        (fun l _ ↦ hHM j l))
    _ ≤ ∑ j, ∑ _ : Fin 3, ENNReal.ofReal (a j)*(B*(K*(∫⁻ x, F x ∂μ))) :=
      Finset.sum_le_sum (fun j _ ↦ Finset.sum_le_sum (fun l _ ↦ hInt j l))
    _ = _ := by
      let T := ∫⁻ x, F x ∂μ
      have hS (j : J) : (∑ _ : Fin 3, ENNReal.ofReal (a j)*(B*(K*T)))=
          ENNReal.ofReal (a j)*((B*(3*K))*T) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      simp only [hS,← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ha j),
        hA,ENNReal.ofReal_one,one_mul,T]

end NHBandPoisson
