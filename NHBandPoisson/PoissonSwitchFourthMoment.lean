module

public import NHBandPoisson.FourIndexGapSum
public import NHBandPoisson.PoissonSwitchMomentDecay
public import NHBandPoisson.PoissonSwitchCountVarianceBound

/-! The fourth moment of a centered switch count over an integer
interval grows at most quadratically with its length. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

private theorem ordered_fourProduct_le {A : ℝ} (hA : 0 < A)
    (hSep : ∀ (d : ℕ) (a : ℝ) (b : Fin 3 → ℝ), (∀ j, (d:ℝ) ≤ dist a (b j)) →
      |∫ p, ∏ i : Fin 4, centeredPoissonUnitSwitchCount (Fin.cases a b i) p ∂law| ≤
        A*Real.exp (-(d:ℝ)/256))
    (s : ℝ) {n : ℕ} (x : Fin 4 → Fin n) (hx : Monotone x) :
    |∫ p, ∏ i : Fin 4, centeredPoissonUnitSwitchCount (s+(x i).val) p ∂law| ≤
      (Real.sqrt A*Real.exp (-(((x 1).val-(x 0).val : ℕ):ℝ)/512))*
        (Real.sqrt A*Real.exp (-(((x 3).val-(x 2).val : ℕ):ℝ)/512)) := by
  let a (i : Fin 4) := s+(x i).val
  let l := (x 1).val-(x 0).val
  let r := (x 3).val-(x 2).val
  have hM : Monotone a := fun i j hij ↦ by
    change s+((x i).val:ℝ) ≤ s+((x j).val:ℝ)
    have h : ((x i).val:ℝ) ≤ ((x j).val:ℝ) := by exact_mod_cast hx hij
    linarith
  have hl : (l:ℝ) = a 1-a 0 := by
    rw [Nat.cast_sub (hx (show (0:Fin 4) ≤ 1 by decide))]
    dsimp [a]
    ring
  have hr : (r:ℝ) = a 3-a 2 := by
    rw [Nat.cast_sub (hx (show (2:Fin 4) ≤ 3 by decide))]
    dsimp [a]
    ring
  have hLeft (j : Fin 3) : (l:ℝ) ≤ dist (a 0) (a j.succ) := by
    have h := hM (show (1:Fin 4) ≤ j.succ by change 1 ≤ j.val+1; omega)
    rw [Real.dist_eq,abs_of_nonpos (by linarith [hM (Fin.zero_le (1:Fin 4))]),hl]
    linarith
  have hRight (j : Fin 3) : (r:ℝ) ≤ dist (a 3) (a j.castSucc) := by
    have h := hM (show j.castSucc ≤ (2:Fin 4) from Nat.le_of_lt_succ j.isLt)
    rw [Real.dist_eq,abs_of_nonneg (by linarith [hM (show (2:Fin 4) ≤ 3 by decide)]),hr]
    linarith
  have hL := hSep l (a 0) (fun j ↦ a j.succ) hLeft
  have hR := hSep r (a 3) (fun j ↦ a j.castSucc) hRight
  have hEqL (p : State) :
      (∏ i : Fin 4, centeredPoissonUnitSwitchCount (Fin.cases (a 0) (fun j ↦ a j.succ) i) p) =
      ∏ i, centeredPoissonUnitSwitchCount (a i) p := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    rfl
  have hEqR (p : State) :
      (∏ i : Fin 4, centeredPoissonUnitSwitchCount (Fin.cases (a 3) (fun j ↦ a j.castSucc) i) p) =
      ∏ i, centeredPoissonUnitSwitchCount (a i) p := by
    conv_lhs => rw [Fin.prod_univ_succ]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    exact mul_comm _ _
  simp only [hEqL] at hL
  simp only [hEqR] at hR
  change |∫ p, ∏ i, centeredPoissonUnitSwitchCount (a i) p ∂law| ≤
    (Real.sqrt A*Real.exp (-(l:ℝ)/512))*(Real.sqrt A*Real.exp (-(r:ℝ)/512))
  have hEq : (Real.sqrt A*Real.exp (-(l:ℝ)/512))*(Real.sqrt A*Real.exp (-(r:ℝ)/512)) =
      A*Real.exp (-((l:ℝ)+r)/512) := by
    calc
      _ = (Real.sqrt A)^2*(Real.exp (-(l:ℝ)/512)*Real.exp (-(r:ℝ)/512)) := by ring
      _ = _ := by rw [Real.sq_sqrt hA.le,← Real.exp_add]; congr 2; ring
  rw [hEq]
  rcases le_total l r with h | h
  · refine hR.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
    have hh : (l:ℝ) ≤ r := by exact_mod_cast h
    linarith
  · refine hL.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le)
    have hh : (r:ℝ) ≤ l := by exact_mod_cast h
    linarith

set_option maxHeartbeats 5000000 in
theorem exists_integral_centeredPoissonUnitSwitchSum_four_le_translate :
    ∃ B > (0:ℝ), ∀ (s : ℝ) (n : ℕ),
      Integrable (fun p ↦ (∑ j : Fin n, centeredPoissonUnitSwitchCount (s+j.val) p)^4) law ∧
      (∫ p, (∑ j : Fin n, centeredPoissonUnitSwitchCount (s+j.val) p)^4 ∂law) ≤ B*(n:ℝ)^2 := by
  obtain ⟨A,hA,hSep⟩ := exists_abs_integral_centeredPoissonUnitSwitchCount_prod_le_exp
  let w (d : ℕ) := Real.sqrt A*Real.exp (-(d:ℝ)/512)
  have hw d : 0 ≤ w d := by unfold w; positivity
  have hWS : Summable w := by
    apply Summable.mul_left
    convert (Real.summable_exp_nat_mul_iff.mpr (by norm_num : -(1:ℝ)/512 < 0)) using 1
    funext d
    congr 1
    ring
  let D := ∑' d, w d
  have hD : 0 ≤ D := tsum_nonneg hw
  refine ⟨24*(D+1)^2,by positivity,fun s n ↦ ?_⟩
  let F (x : Fin 4 → Fin n) := |∫ p, ∏ i, centeredPoissonUnitSwitchCount (s+(x i).val) p ∂law|
  have hPerm x (σ : Equiv.Perm (Fin 4)) : F (x ∘ σ) = F x := by
    unfold F
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun p ↦ Equiv.prod_comp σ (fun i ↦ centeredPoissonUnitSwitchCount (s+(x i).val) p)
  have hSum := sum_fourIndex_le_of_outerGaps hw hPerm (ordered_fourProduct_le hA hSep s)
  have hInt (x : Fin 4 → Fin n) := integrable_centeredPoissonUnitSwitchCount_prod (fun i ↦ s+(x i).val)
  have hWD : (∑ d : Fin n, w d.val) ≤ D := by
    rw [Fin.sum_univ_eq_sum_range w]
    exact hWS.sum_le_tsum (Finset.range n) (fun d _ ↦ hw d)
  have hPow (p : State) : (∑ j : Fin n, centeredPoissonUnitSwitchCount (s+j.val) p)^4 =
      ∑ x : Fin 4 → Fin n, ∏ i, centeredPoissonUnitSwitchCount (s+(x i).val) p :=
    Fintype.sum_pow (fun j : Fin n ↦ centeredPoissonUnitSwitchCount (s+j.val) p) 4
  refine ⟨(integrable_finsetSum Finset.univ (fun x _ ↦ hInt x)).congr
    (ae_of_all _ fun p ↦ (hPow p).symm),?_⟩
  calc
    _ = (∫ p, ∑ x : Fin 4 → Fin n, ∏ i, centeredPoissonUnitSwitchCount (s+(x i).val) p ∂law) :=
      integral_congr_ae (ae_of_all _ hPow)
    _ = ∑ x : Fin 4 → Fin n, ∫ p, ∏ i, centeredPoissonUnitSwitchCount (s+(x i).val) p ∂law :=
      integral_finsetSum Finset.univ (fun x _ ↦ hInt x)
    _ ≤ ∑ x, F x := Finset.sum_le_sum (fun x _ ↦ le_abs_self _)
    _ ≤ 24*(n:ℝ)^2*(∑ d : Fin n, w d.val)^2 := hSum
    _ ≤ _ := by
      rw [mul_comm (24*(D+1)^2),← mul_assoc,mul_comm ((n:ℝ)^2) 24]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun d _ ↦ hw d.val)
        (hWD.trans (le_add_of_nonneg_right zero_le_one)) _

theorem exists_integral_centeredPoissonUnitSwitchSum_four_le :
    ∃ B > (0:ℝ), ∀ n : ℕ,
      (∫ p, (∑ j : Fin n, centeredPoissonUnitSwitchCount (j.val:ℝ) p)^4 ∂law) ≤ B*(n:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := exists_integral_centeredPoissonUnitSwitchSum_four_le_translate
  exact ⟨B,hB,fun n ↦ by simpa only [zero_add] using (h 0 n).2⟩

theorem exists_integrable_centeredPoissonLineSwitchCountReal_four_and_le_nat :
    ∃ B > (0:ℝ), ∀ n : ℕ,
      Integrable (fun p ↦ (poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*(4/Real.pi))^4) law ∧
      (∫ p, (poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*(4/Real.pi))^4 ∂law) ≤ B*(n:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := exists_integral_centeredPoissonUnitSwitchSum_four_le_translate
  refine ⟨B,hB,fun n ↦ ?_⟩
  have hAe : (fun p ↦ (poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*(4/Real.pi))^4) =ᵐ[law]
      fun p ↦ (∑ j : Fin n, centeredPoissonUnitSwitchCount (j.val:ℝ) p)^4 := by
    filter_upwards [ae_poissonLineSwitchCountReal_eq_unitSum n] with p hp
    rw [hp]
    congr 1
    unfold poissonUnitSwitchSum centeredPoissonUnitSwitchCount
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (poissonUnitSwitchCount (j:ℝ) p:ℝ)-4/Real.pi),
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hI : Integrable (fun p ↦ (∑ j : Fin n, centeredPoissonUnitSwitchCount (j.val:ℝ) p)^4) law := by
    simpa only [zero_add] using (h 0 n).1
  exact ⟨hI.congr hAe.symm,(le_of_eq (integral_congr_ae hAe)).trans (by
    simpa only [zero_add] using (h 0 n).2)⟩

theorem exists_integral_centeredPoissonLineSwitchCountReal_four_le_nat :
    ∃ B > (0:ℝ), ∀ n : ℕ,
      (∫ p, (poissonLineSwitchCountReal (n:ℝ) p-(n:ℝ)*(4/Real.pi))^4 ∂law) ≤ B*(n:ℝ)^2 := by
  obtain ⟨B,hB,h⟩ := exists_integrable_centeredPoissonLineSwitchCountReal_four_and_le_nat
  exact ⟨B,hB,fun n ↦ (h n).2⟩

end NHBandPoisson.PlanarPoissonSample
