module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Bounds

/-! Bounded spatial sources give a factorial majorant for the rank-one
ordinary determinant expansion, including large site occupations. -/

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem crossoverArc_occupationCoefficient_le (W j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (W.choose j : ℝ) * x^j ≤ ((W : ℝ)*x)^j / (j.factorial : ℝ) := by
  rw [mul_pow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div j W) (pow_nonneg hx j)

def crossoverArcOccupationWeight {I : Type*} [Fintype I] (W : ℕ) (x : I → ℝ) (b : I → Fin (W+1)) : ℝ :=
  ∏ i : I, (W.choose (b i).val : ℝ) * (x i)^(b i).val

theorem sum_crossoverArcOccupationWeight_tilt_le {I : Type*} [Fintype I] [DecidableEq I]
    (W : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (s : ℝ) :
    (∑ b : I → Fin (W+1), Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s) *
      crossoverArcOccupationWeight W x b) ≤
      Real.exp ((W : ℝ)*(∑ i : I, x i)*Real.exp s) := by
  classical
  have hTilt (b : I → Fin (W+1)) :
      Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s) * crossoverArcOccupationWeight W x b =
        ∏ i : I, (W.choose (b i).val : ℝ) * (x i*Real.exp s)^(b i).val := by
    rw [crossoverArcOccupationWeight, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_nat_mul, mul_pow]
    ring
  simp only [hTilt]
  rw [← Fintype.prod_sum (κ := fun _ : I ↦ Fin (W+1))
    (fun i (j : Fin (W+1)) ↦ (W.choose j.val : ℝ)*(x i*Real.exp s)^j.val),
    show (W : ℝ)*(∑ i : I, x i)*Real.exp s =
    ∑ i : I, (W : ℝ)*(x i*Real.exp s) by rw [Finset.mul_sum, Finset.sum_mul]; simp only [mul_assoc],
    Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (hx i) (Real.exp_nonneg _)) _)
  · intro i _
    have hy : 0 ≤ x i*Real.exp s := mul_nonneg (hx i) (Real.exp_nonneg _)
    have h := add_pow (x i*Real.exp s) (1:ℝ) W
    simp only [one_pow, mul_one] at h
    have hEq : (∑ j : Fin (W+1), (W.choose j.val : ℝ)*(x i*Real.exp s)^j.val) =
        (1 + x i*Real.exp s)^W := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (W.choose j : ℝ)*(x i*Real.exp s)^j),
        add_comm (1:ℝ), h]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq, Real.exp_nat_mul]
    have hBase : 1 + x i*Real.exp s ≤ Real.exp (x i*Real.exp s) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    exact pow_le_pow_left₀ (add_nonneg zero_le_one hy) hBase W

/-- The ordinary coefficients with total occupation at least `q`. The
same bound applies when any row block alone reaches `q`. -/
theorem sum_crossoverArcOccupationWeight_high_le {I : Type*} [Fintype I] [DecidableEq I]
    (W q : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    (∑ b ∈ (Finset.univ : Finset (I → Fin (W+1))).filter
      (fun b ↦ q ≤ ∑ i : I, (b i : ℕ)), crossoverArcOccupationWeight W x b) ≤
      Real.exp ((W : ℝ)*(∑ i : I, x i)*Real.exp s - (q : ℝ)*s) := by
  classical
  let A := (Finset.univ : Finset (I → Fin (W+1))).filter (fun b ↦ q ≤ ∑ i : I, (b i : ℕ))
  change (∑ b ∈ A, crossoverArcOccupationWeight W x b) ≤ _
  have hNonneg (b : I → Fin (W+1)) : 0 ≤ crossoverArcOccupationWeight W x b := by
    unfold crossoverArcOccupationWeight
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx i) _)
  calc
    _ ≤ ∑ b ∈ A, Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s - (q : ℝ)*s) *
        crossoverArcOccupationWeight W x b := by
      apply Finset.sum_le_sum
      intro b hb
      have hq : (q : ℝ) ≤ ∑ i : I, ((b i : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hb).2
      exact le_mul_of_one_le_left (hNonneg b) (Real.one_le_exp (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_right hq hs)))
    _ ≤ ∑ b : I → Fin (W+1), Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s - (q : ℝ)*s) *
        crossoverArcOccupationWeight W x b := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun b _ _ ↦ mul_nonneg (Real.exp_nonneg _) (hNonneg b))
    _ ≤ _ := by
      have h (b : I → Fin (W+1)) :
          Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s - (q : ℝ)*s) *
            crossoverArcOccupationWeight W x b =
              Real.exp (-(q : ℝ)*s) * (Real.exp ((∑ i : I, ((b i : ℕ) : ℝ))*s) *
                crossoverArcOccupationWeight W x b) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
      simp only [h, ← Finset.mul_sum]
      rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
      exact (mul_le_mul_of_nonneg_left (sum_crossoverArcOccupationWeight_tilt_le W x hx s)
        (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

def crossoverArcSiteHighOccupations (I : Type*) [Fintype I] [DecidableEq I] (W q : ℕ) :
    Finset (I → Fin (W+1)) :=
  Finset.univ.filter (fun b ↦ ∃ i : I, q ≤ (b i : ℕ))

theorem sum_crossoverArcOccupationWeight_siteHigh_le {I : Type*} [Fintype I] [DecidableEq I]
    (W q : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {s : ℝ} (hs : 0 ≤ s) :
    (∑ b ∈ crossoverArcSiteHighOccupations I W q, crossoverArcOccupationWeight W x b) ≤
      Real.exp ((W : ℝ)*(∑ i : I, x i)*Real.exp s - (q : ℝ)*s) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans
    (sum_crossoverArcOccupationWeight_high_le W q x hx hs)
  · intro b hb
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (show b ∈ _ from hb)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans
      (Finset.single_le_sum (f := fun i : I ↦ (b i : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))⟩
  · intro b _ _
    unfold crossoverArcOccupationWeight
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx i) _)

theorem sum_crossoverArcOccupationWeight_siteHigh_le_exp_neg_width_log {I : Type*}
    [Fintype I] [DecidableEq I] (W q : ℕ) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hwidth : max (Real.exp 1) ((4*C/δ)^2) ≤ (W : ℝ))
    (hMass : (W : ℝ)*(∑ i : I, x i) ≤ C) (hq : δ*(W : ℝ) ≤ (q : ℝ)) :
    (∑ b ∈ crossoverArcSiteHighOccupations I W q, crossoverArcOccupationWeight W x b) ≤
      Real.exp (-(δ/4)*(W : ℝ)*Real.log W) := by
  have hW : 0 < (W : ℝ) := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hwidth)
  have hlog : 1 ≤ Real.log W := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hW]
    exact (le_max_left _ _).trans hwidth
  let s := Real.log W/2
  let t := Real.exp s
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have ht : 0 < t := Real.exp_pos _
  have ht2 : t^2=(W : ℝ) := by
    rw [show t=Real.exp (Real.log W/2) from rfl, ← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(Real.log W/2)=Real.log W by ring, Real.exp_log hW]
  have hCt : 4*C/δ ≤ t := by
    have h := (le_max_right (Real.exp 1) ((4*C/δ)^2)).trans hwidth
    rw [← ht2] at h
    have h₀ : 0 ≤ 4*C/δ := div_nonneg (mul_nonneg (by norm_num) hC) hδ.le
    nlinarith only [h, h₀, ht]
  have hδt : C ≤ δ*t/4 := by
    have h := (div_le_iff₀ hδ).mp hCt
    linarith
  have hCost : C*t ≤ δ*(W : ℝ)/4 := by
    rw [← ht2]
    nlinarith only [mul_le_mul_of_nonneg_right hδt ht.le]
  have hScale : δ*(W : ℝ)/4 ≤ δ*(W : ℝ)*Real.log W/4 := by
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4)).mpr
      (le_mul_of_one_le_right (mul_nonneg hδ.le hW.le) hlog)
  refine (sum_crossoverArcOccupationWeight_siteHigh_le W q x hx hs).trans
    (Real.exp_le_exp.mpr ?_)
  change (W : ℝ)*(∑ i : I, x i)*t - (q : ℝ)*s ≤ _
  have hp := (mul_le_mul_of_nonneg_right hMass ht.le).trans (hCost.trans hScale)
  have hm := mul_le_mul_of_nonneg_right hq hs
  simp only [s] at hm ⊢
  linarith only [hp, hm]

theorem sum_crossoverArcOccupationWeight_microscopic_siteHigh_le {L W q : ℕ}
    (c : Fin L → ℂ) {K C δ : ℝ} (hc : ∀ i, ‖c i‖ ≤ K) (hδ : 0 < δ)
    (hL : 0 < L)
    (hwidth : max (Real.exp 1) ((4*(Real.exp C*K^2)/δ)^2) ≤ (W : ℝ))
    (hq : δ*(W : ℝ) ≤ (q : ℝ)) :
    let x : Fin L → ℝ := fun i ↦ Real.exp C*‖c i‖^2/((W:ℝ)*L)
    (∑ b ∈ crossoverArcSiteHighOccupations (Fin L) W q, crossoverArcOccupationWeight W x b) ≤
      Real.exp (-(δ/4)*(W : ℝ)*Real.log W) := by
  intro x
  have hW : 0 < (W : ℝ) := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hwidth)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hX (i : Fin L) : 0 ≤ x i := by dsimp [x]; positivity
  have hMass : (W : ℝ)*(∑ i : Fin L, x i) ≤ Real.exp C*K^2 := by
    calc
      _ ≤ (W:ℝ)*(∑ _i : Fin L, Real.exp C*K^2/((W:ℝ)*L)) := by
        apply mul_le_mul_of_nonneg_left _ hW.le
        apply Finset.sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (Real.exp_nonneg _))
          (mul_nonneg hW.le hL'.le)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  exact sum_crossoverArcOccupationWeight_siteHigh_le_exp_neg_width_log W q x hX
    (mul_nonneg (Real.exp_nonneg _) (sq_nonneg K)) hδ hwidth hMass hq

end NHBandPoisson
