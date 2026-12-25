module

public import NHBandPoisson.CrossoverRankOneReferenceEnergy
public import NHBandPoisson.CrossoverGaussianReferenceSupTail

/-! The whole paired reference lies in a vanishing increment
neighborhood while its squared increment energy is tight. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem tendsto_measureReal_crossoverRankOneReference_increment_tail
    (L : ℕ → ℕ) (W t : ℕ → ℝ) (w : ℕ → ℕ → ℝ) {A B ε : ℝ}
    (hW : Tendsto W atTop atTop) (hA : 0≤A) (hB : 0≤B) (hε : 0<ε)
    (hAspect : ∀ᶠ n in atTop, (L n:ℝ)≤A*W n)
    (hWts : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (L n), |w n j|)≤B)
    (ht : Tendsto t atTop (𝓝 0)) :
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ (Measure.prod (ν n) (ν n)).real
      {x | ∃ i, ε < |crossoverRankOneReferenceIncrement (w n) (W n) true x i| ∨
        ε < |crossoverRankOneReferenceIncrement (w n) (W n) false x i+t n|}) atTop (𝓝 0) := by
  intro ν
  let F (n : ℕ) (x : Fin (L n) → ℝ) (i : Fin (L n)) :=
    crossoverFilteredInnovation (finRotate (L n)).symm (Finset.range (L n)) (w n) x i/Real.sqrt (W n)
  let S (n : ℕ) : Set (Fin (L n) → ℝ) := {x | ∃ i, ε < |F n x i|}
  let T (n : ℕ) : Set (Fin (L n) → ℝ) := {x | ∃ i, ε < |F n x i+t n|}
  have hS : Tendsto (fun n ↦ (ν n).real (S n)) atTop (𝓝 0) := by
    have h := tendsto_measureReal_crossoverFilteredGaussian_increment_tail L W (fun _ ↦ 0) w
      hW hA hB hε hAspect hWts tendsto_const_nhds
    refine h.congr fun n ↦ ?_
    simp only [S,F,ν,add_zero,div_eq_mul_inv,mul_comm]
  have hT : Tendsto (fun n ↦ (ν n).real (T n)) atTop (𝓝 0) := by
    have h := tendsto_measureReal_crossoverFilteredGaussian_increment_tail L W t w hW hA hB hε
      hAspect hWts ht
    refine h.congr fun n ↦ ?_
    simp only [T,F,ν,div_eq_mul_inv,mul_comm]
  have hU := hS.add hT
  rw [zero_add] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun _ ↦ measureReal_nonneg
  · filter_upwards with n
    have hEq : {x | ∃ i, ε < |crossoverRankOneReferenceIncrement (w n) (W n) true x i| ∨
        ε < |crossoverRankOneReferenceIncrement (w n) (W n) false x i+t n|} =
        (S n ×ˢ univ)∪(univ ×ˢ T n) := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_prod,Set.mem_univ,true_and,and_true,
        S,T,F,crossoverRankOneReferenceIncrement,ite_true,ite_false,Bool.false_eq_true]
      exact exists_or
    rw [hEq]
    exact (measureReal_union_le _ _).trans_eq (by simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul])

theorem abs_crossoverScalarFilterVariance_le {L : ℕ} [NeZero L] (w : ℕ → ℝ) :
    |crossoverScalarFilterVariance L w|≤(∑ j ∈ Finset.range L, |w j|)^2 := by
  have h := abs_crossoverScalarFilterLagCovariance_le (L:=L) w 0
  simpa only [crossoverScalarFilterLagCovariance_eq_fin_sum,Fin.ofNat_zero,add_zero,← pow_two,
    crossoverScalarFilterVariance] using h

theorem exists_crossoverRankOneReferenceEnergy_tight {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q W : ℕ → ℝ) (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ)) (m : ℤ) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀ M>0,
      (Measure.prod (ν n) (ν n)).real
        {x | M<crossoverRankOneReferenceEnergy (w n) (W n) (crossoverRankOneWindingMean (L n) m) x}≤C/M := by
  intro L w ν
  let A := |τ|+1
  let P := 24/δ^2
  let c := 2*Real.pi*(m:ℝ)
  let C := 2*A*P^2+c^2
  have hA : 0≤A := by unfold A; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  have hAsp := hAspect.abs.eventually_lt_const (show |τ|<A by unfold A; linarith)
  filter_upwards [hBulk,hW.eventually_gt_atTop 0,hAsp] with n hn hWn hL M hM
  let w₀ := crossoverScalarARWeight (q n) (L n)
  have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
    simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos _) (Nat.zero_le (L n))
  have hW₁ : (∑ j ∈ Finset.range (L n), |w n j|)≤P :=
    (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) w₀).trans
      ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
  have hV : crossoverScalarFilterVariance (L n) (w n)≤P^2 :=
    (le_abs_self _).trans ((abs_crossoverScalarFilterVariance_le (w n)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hW₁ 2))
  have hL₀ : 0<(L n:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hL₁ : 1≤(L n:ℝ) := by exact_mod_cast Nat.succ_pos (l n)
  have ht : (L n:ℝ)*(crossoverRankOneWindingMean (L n) m)^2≤c^2 := by
    have ht' : (L n:ℝ)*(crossoverRankOneWindingMean (L n) m)^2=c^2/(L n:ℝ) := by
      change (L n:ℝ)*(c/(L n:ℝ))^2=_
      field_simp [hL₀.ne']
    rw [ht']
    exact div_le_self (sq_nonneg _) hL₁
  refine (measureReal_crossoverRankOneReferenceEnergy_tail_le (l:=l n) w₀ hWn.le
    (crossoverRankOneWindingMean (L n) m) hM).trans ?_
  apply div_le_div_of_nonneg_right _ hM.le
  apply add_le_add _ ht
  have H : (L n:ℝ)/W n≤A := (le_abs_self _).trans hL.le
  have hVV : 0≤crossoverScalarFilterVariance (L n) (w n) :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left H (by norm_num)) hV hVV (by positivity)

end NHBandPoisson
