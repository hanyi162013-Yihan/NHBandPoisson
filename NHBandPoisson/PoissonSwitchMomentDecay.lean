module

public import NHBandPoisson.PoissonSwitchSingletonMoment

/-! Polynomial factors from clipping can be absorbed into the
exponential stabilization bound. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

private theorem abs_unitSwitchProduct_le (a : Fin 4 → ℝ) (p : State) :
    |∏ i, centeredPoissonUnitSwitchCount (a i) p| ≤
      4^3*∑ i, |centeredPoissonUnitSwitchCount (a i) p|^4 := by
  let x (i : Fin 4) := |centeredPoissonUnitSwitchCount (a i) p|
  have h₀ i : 0 ≤ x i := abs_nonneg _
  rw [Finset.abs_prod]
  change (∏ i, x i) ≤ _
  calc
    _ ≤ ∏ _ : Fin 4, ∑ j, x j := Finset.prod_le_prod₀ (fun i _ ↦ h₀ i)
      (fun i _ ↦ Finset.single_le_sum (fun j _ ↦ h₀ j) (Finset.mem_univ i))
    _ = (∑ i, x i)^4 := by simp
    _ ≤ _ := by
      simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
        pow_sum_le_card_mul_sum_pow (s:=Finset.univ) (f:=x) (fun i _ ↦ h₀ i) 3

theorem integrable_centeredPoissonUnitSwitchCount_prod (a : Fin 4 → ℝ) :
    Integrable (fun p ↦ ∏ i, centeredPoissonUnitSwitchCount (a i) p) law := by
  refine ((integrable_finsetSum Finset.univ (fun i _ ↦
    integrable_abs_centeredPoissonUnitSwitchCount_pow 4 (a i))).const_mul (4^3:ℝ)).mono'
    (Finset.measurable_fun_prod Finset.univ (fun i _ ↦
      measurable_centeredPoissonUnitSwitchCount (a i))).aestronglyMeasurable ?_
  exact ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using abs_unitSwitchProduct_le a p

private theorem exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le :
    ∃ B > (0:ℝ), ∀ a : Fin 4 → ℝ,
      |∫ p, ∏ i, centeredPoissonUnitSwitchCount (a i) p ∂law| ≤ B := by
  obtain ⟨M,hM,hBound⟩ := exists_integral_abs_centeredPoissonUnitSwitchCount_pow_le 4
  refine ⟨4^4*M,by positivity,fun a ↦ ?_⟩
  have hInt (i : Fin 4) := integrable_abs_centeredPoissonUnitSwitchCount_pow 4 (a i)
  have h := integral_mono ((integrable_centeredPoissonUnitSwitchCount_prod a).abs)
    ((integrable_finsetSum Finset.univ (fun i _ ↦ hInt i)).const_mul (4^3:ℝ))
    (abs_unitSwitchProduct_le a)
  apply abs_integral_le_integral_abs.trans (h.trans ?_)
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ ↦ hInt i)]
  calc
    _ ≤ 4^3*∑ _ : Fin 4, M := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ ↦ hBound (a i))) (by positivity)
    _ = _ := by simp; ring

set_option maxHeartbeats 5000000 in
private theorem switchMomentEnvelope (C M L : ℝ) (hC : 0 < C) (hM : 0 < M) (hL : 0 ≤ L) :
    ∃ A > (0:ℝ), ∀ z ≥ (8:ℝ),
      Real.sqrt (C*Real.exp (-z/64)+z^2*Real.exp (-(Real.pi*(z/4)^2))) *
        (4*Real.sqrt (5^7*((1+z+L)^8+4*M))+(z+L)^3) ≤ A*Real.exp (-z/256) := by
  let D := Real.sqrt (5^7*((1+L)^8+4*M))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  let E := 4*D+(1+L)^3
  have hE : 0 < E := by unfold E; positivity
  let A := Real.sqrt (C+1)*E*(((5 : ℕ).factorial:ℝ)*256^5*Real.exp (1/256))
  refine ⟨A,by unfold A; positivity,fun z hz ↦ ?_⟩
  let u := 1+z
  have hz₀ : 0 ≤ z := by linarith
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hπ : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hDecay : Real.exp (-(Real.pi*(z/4)^2)) ≤ Real.exp (-z/64) := by
    apply Real.exp_le_exp.mpr
    have hπ' := mul_le_mul_of_nonneg_right hπ (sq_nonneg (z/4))
    nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hz)]
  have hS : Real.sqrt (C*Real.exp (-z/64)+z^2*Real.exp (-(Real.pi*(z/4)^2))) ≤
      Real.sqrt (C+1)*u*Real.exp (-z/128) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ (C+z^2)*Real.exp (-z/64) := by
        rw [add_mul]
        gcongr
      _ ≤ (C+1)*u^2*Real.exp (-z/64) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have h₁ : 1 ≤ u^2 := one_le_pow₀ hu
        have h₂ : z^2 ≤ u^2 := pow_le_pow_left₀ hz₀ (by dsimp [u]; linarith) 2
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr h₁)]
      _ = _ := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
        congr 2
        norm_num
        ring
  have h₁ : 1+z+L ≤ (1+L)*u := by dsimp [u]; nlinarith [mul_nonneg hz₀ hL]
  have h₂ : z+L ≤ (1+L)*u := by linarith
  have hB : 4*Real.sqrt (5^7*((1+z+L)^8+4*M))+(z+L)^3 ≤ E*u^4 := by
    have hPow : Real.sqrt (5^7*((1+z+L)^8+4*M)) ≤ D*u^4 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow,← pow_mul,show 4*2=8 by decide]
      unfold D
      rw [Real.sq_sqrt (by positivity),mul_assoc,add_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h₁ _
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
    have hCube : (z+L)^3 ≤ (1+L)^3*u^4 := by
      calc
        _ ≤ ((1+L)*u)^3 := pow_le_pow_left₀ (by positivity) h₂ _
        _ = (1+L)^3*u^3 := mul_pow _ _ _
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [show u^4 = u^3*u from pow_succ u 3]
          exact le_mul_of_one_le_right (pow_nonneg hu₀ _) hu
    unfold E
    linarith
  have hPoly : u^5*Real.exp (-z/128) ≤
      (((5 : ℕ).factorial:ℝ)*256^5*Real.exp (1/256))*Real.exp (-z/256) := by
    have h := (div_le_iff₀ (by norm_num : (0:ℝ) < (5 : ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp (x:=u/256) (by positivity) 5)
    calc
      _ = (u/256)^5*256^5*Real.exp (-z/128) := by rw [div_pow]; field_simp
      _ ≤ (Real.exp (u/256)*((5 : ℕ).factorial:ℝ))*256^5*Real.exp (-z/128) := by gcongr
      _ = _ := by
        have hArg : u/256+(-z/128) = 1/256+(-z/256) := by dsimp [u]; ring
        calc
          _ = ((5 : ℕ).factorial:ℝ)*256^5*(Real.exp (u/256)*Real.exp (-z/128)) := by ring
          _ = _ := by rw [← Real.exp_add,hArg,Real.exp_add]; ring
  calc
    _ ≤ (Real.sqrt (C+1)*u*Real.exp (-z/128))*(E*u^4) :=
      mul_le_mul hS hB (by positivity) (by positivity)
    _ = (Real.sqrt (C+1)*E)*(u^5*Real.exp (-z/128)) := by ring
    _ ≤ (Real.sqrt (C+1)*E)*(((↑((5 : ℕ).factorial):ℝ)*256^5*Real.exp (1/256))*Real.exp (-z/256)) :=
      mul_le_mul_of_nonneg_left hPoly (by positivity)
    _ = _ := by unfold A; ring

set_option maxHeartbeats 3000000 in
theorem exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le_exp :
    ∃ A > (0:ℝ), ∀ (d : ℕ) (a : ℝ) (b : Fin 3 → ℝ) (_hDist : ∀ j, (d:ℝ) ≤ dist a (b j)),
      |∫ p, ∏ i : Fin 4, centeredPoissonUnitSwitchCount (Fin.cases a b i) p ∂law| ≤
        A*Real.exp (-(d:ℝ)/256) := by
  obtain ⟨C,hC,M,hM,hSep⟩ := exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le_of_separated
  obtain ⟨A,hA,hExp⟩ := switchMomentEnvelope C M (4/Real.pi) hC hM (by positivity)
  obtain ⟨B,hB,hBound⟩ := exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le
  refine ⟨A+B*Real.exp (8/256),by positivity,fun d a b hDist ↦ ?_⟩
  by_cases hd : 8 ≤ d
  · refine (hSep d hd a b hDist).trans ((hExp d (by exact_mod_cast hd)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _)
  · have hd' : (d:ℝ) ≤ 8 := by exact_mod_cast (le_of_not_ge hd)
    refine (hBound (Fin.cases (motive:=fun _ : Fin 4 ↦ ℝ) a b)).trans ?_
    have h := Real.one_le_exp_iff.mpr (show 0 ≤ 8/256+(-(d:ℝ)/256) by linarith)
    calc
      B ≤ B*Real.exp (8/256+(-(d:ℝ)/256)) := le_mul_of_one_le_right hB.le h
      _ = B*Real.exp (8/256)*Real.exp (-(d:ℝ)/256) := by rw [Real.exp_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (Real.exp_nonneg _)

end NHBandPoisson.PlanarPoissonSample
