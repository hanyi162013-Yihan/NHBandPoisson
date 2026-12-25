module

public import NHBandPoisson.CrossoverScalarQuarticGaussian

/-! Removing the sample mean amounts to centering the cyclic
filter coefficients. The pinned quartic average therefore
satisfies the same order of mean-square concentration. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

theorem finRotate_symm_pow_apply_sub_cast {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    ((finRotate n).symm^k) i = i-Fin.ofNat n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Fin.ofNat n (k+1)=Fin.ofNat n k+1 := by
      apply Fin.ext
      change (k+1)%n=((k%n)+(1%n))%n
      exact Nat.add_mod _ _ _
    rw [pow_succ',Equiv.Perm.mul_apply,ih,finRotate_symm_apply,h]
    abel

theorem sum_crossoverScalarOrbit {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ k ∈ Finset.range n, x (((finRotate n).symm^k) i)) = ∑ j, x j := by
  let : NeZero n := i.neZero
  let e : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans (Equiv.addLeft i)
  have he (j : Fin n) : ((finRotate n).symm^(j:ℕ)) i = e j := by
    rw [finRotate_symm_pow_apply_sub_cast]
    change i-Fin.ofNat n j.val=i+(-j)
    rw [show Fin.ofNat n j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt),sub_eq_add_neg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [he]
  exact Equiv.sum_comp e x

def crossoverPinnedScalarFilter (n : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  w j-(∑ k ∈ Finset.range n, w k)/(n:ℝ)

theorem crossoverFilteredInnovation_pinned_eq {n : ℕ} (w : ℕ → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    let e := (finRotate n).symm
    let f := crossoverFilteredInnovation e (Finset.range n) w x
    crossoverFilteredInnovation e (Finset.range n) (crossoverPinnedScalarFilter n w) x i =
      f i-(∑ j, f j)/(n:ℝ) := by
  intro e f
  have hMean : (∑ j, f j)=(∑ k ∈ Finset.range n, w k)*(∑ j, x j) := by
    unfold f crossoverFilteredInnovation
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum,Equiv.sum_comp (e^k) x]
  have hCorr :
      (∑ k ∈ Finset.range n, ((∑ j ∈ Finset.range n, w j)/(n:ℝ))*x ((e^k) i)) =
        (∑ j, f j)/(n:ℝ) := by
    rw [← Finset.mul_sum,sum_crossoverScalarOrbit,hMean]
    ring
  unfold crossoverFilteredInnovation crossoverPinnedScalarFilter
  simp only [sub_mul,Finset.sum_sub_distrib]
  change f i - _ = f i - _
  rw [hCorr]

theorem sum_abs_crossoverPinnedScalarFilter_le {n : ℕ} (hn : 0<n) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, |crossoverPinnedScalarFilter n w j|)≤
      2*(∑ j ∈ Finset.range n, |w j|) := by
  let s := (∑ j ∈ Finset.range n, w j)/(n:ℝ)
  have hN : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hS : (n:ℝ)*|s| ≤ ∑ j ∈ Finset.range n, |w j| := by
    unfold s
    rw [abs_div,abs_of_nonneg hN.le,mul_div_cancel₀ _ hN.ne']
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ j ∈ Finset.range n, (|w j| + |s|) :=
      Finset.sum_le_sum fun j _ ↦ abs_sub _ _
    _ = (∑ j ∈ Finset.range n, |w j|)+(n:ℝ)*|s| := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := by linarith only [hS]

theorem integral_sq_crossoverPinnedScalarARQuarticAverage_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ)
    {n : ℕ} (hn : 0<n) {W : ℝ} (hW : 0<W) :
    let e := (finRotate n).symm
    let w := crossoverScalarARWeight q n
    let f (x : Fin n → ℝ) := crossoverFilteredInnovation e (Finset.range n) w x
    let X (x : Fin n → ℝ) (i : Fin n) := f x i-(∑ j, f x j)/(n:ℝ)
    let g := crossoverPinnedScalarFilter n w
    (∫ x : Fin n → ℝ, ((∑ i, (crossoverScalarActionQuartic q (X x (e i)) (X x i)-
      crossoverScalarQuarticReferenceMean e (Finset.range n) g q i))/W)^2
        ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      ((n:ℝ)/W^2)*crossoverCyclicMonomialVarianceBound 4*(24/δ^2)^8 := by
  intro e w f X g
  have hX (x : Fin n → ℝ) (i : Fin n) : X x i =
      crossoverFilteredInnovation e (Finset.range n) g x i :=
    (crossoverFilteredInnovation_pinned_eq w x i).symm
  have hWts := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hBulk hn (Nat.zero_le n)
  simp only [Nat.Ico_zero_eq_range,pow_zero,mul_one] at hWts
  have hG : (∑ j ∈ Finset.range n, |g j|)≤24/δ^2 := by
    refine (sum_abs_crossoverPinnedScalarFilter_le hn w).trans ?_
    exact (mul_le_mul_of_nonneg_left hWts (by norm_num)).trans_eq (by ring)
  have h := integral_sq_crossoverScalarQuarticGaussianSum_le e (Finset.range n) g Finset.univ
    hq (hBulk.trans (sub_le_self _ hδ.le))
  simp only [Finset.card_univ,Fintype.card_fin] at h
  simp_rw [hX,div_pow,div_eq_mul_inv]
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (sq_nonneg W))).trans ?_
  have hV := crossoverCyclicMonomialVarianceBound_nonneg 4
  calc
    _ ≤ (n:ℝ)*crossoverCyclicMonomialVarianceBound 4*(24/δ^2)^8*(W^2)⁻¹ := by gcongr
    _ = _ := by ring

end NHBandPoisson
