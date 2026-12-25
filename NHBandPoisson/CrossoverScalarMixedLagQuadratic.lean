module

public import NHBandPoisson.CrossoverScalarLagQuadraticLimit
public import Mathlib.MeasureTheory.Integral.Prod

/-! Products of the two independent scalar references have zero
limiting quadratic average, uniformly over cyclic lags. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

variable {L : ℕ} [NeZero L]
local notation "J" => Fin L
local notation "μ" => Measure.pi (fun _ : J ↦ gaussianReal 0 1)

theorem integrable_crossoverFilteredScalar_mul (w : ℕ → ℝ) (i j : J) :
    let e := (finRotate L).symm
    let X := crossoverFilteredInnovation e (Finset.range L) w
    Integrable (fun x ↦ X x i*X x j) μ := by
  intro e X
  let k := (j-i).val
  have hK : (e^k) j=i := by
    rw [show (e^k) j=j-Fin.ofNat L k from finRotate_symm_pow_apply_sub_cast k j,
      show Fin.ofNat L k=j-i from Fin.ext (Nat.mod_eq_of_lt (j-i).isLt)]
    abel
  have h := integrable_crossoverFilteredMonomial e (Finset.range L) w (![k,0]:Fin 2 → ℕ) j
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,pow_zero,
    Equiv.Perm.one_apply,hK,X] using h

private theorem sum_abs_integral_crossoverFilteredScalar_mul_le (w : ℕ → ℝ) (i : J) :
    let e := (finRotate L).symm
    let X := crossoverFilteredInnovation e (Finset.range L) w
    (∑ j, |∫ x, X x i*X x j ∂μ|)≤(∑ h ∈ Finset.range L, |w h|)^2 := by
  intro e X
  let A := ∑ h ∈ Finset.range L, |w h|
  have hCov (j : J) : (∫ x, X x i*X x j ∂μ)=∑ h : J, w (i-h).val*w (j-h).val := by
    exact (integral_crossoverFilteredScalar_mul w i j).trans (crossoverScalarFilterDual_covariance w i j)
  simp_rw [hCov]
  calc
    _ ≤ ∑ j : J, ∑ h : J, |w (i-h).val| *|w (j-h).val| := by
      refine Finset.sum_le_sum (g:=fun j : J ↦ ∑ h : J, |w (i-h).val| * |w (j-h).val|) fun j _ ↦ ?_
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun h : J ↦ w (i-h).val*w (j-h).val) Finset.univ
    _ = ∑ h : J, |w (i-h).val| *(∑ j : J, |w (j-h).val|) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      have hA : ∑ j : J, |w j.val|=A :=
        Fin.sum_univ_eq_sum_range (fun j ↦ |w j|) L
      have hShift (h : J) : (∑ j : J, |w (j-h).val|)=A := by
        have h := (Equiv.sum_comp (Equiv.addRight (-h)) (fun j : J ↦ |w j.val|)).trans hA
        simpa only [Equiv.coe_addRight,← sub_eq_add_neg] using h
      have hFlip : (∑ h : J, |w (i-h).val|)=A := by
        let p : Equiv.Perm J := (Equiv.neg J).trans (Equiv.addLeft i)
        have hp (h : J) : p h=i-h := by simp [p,sub_eq_add_neg]
        exact (by simpa only [hp] using Equiv.sum_comp p (fun j : J ↦ |w j.val|) :
          (∑ h : J, |w (i-h).val|)=∑ h : J, |w h.val|).trans hA
      simp only [hShift,← Finset.sum_mul,hFlip,pow_two]
      rfl

def crossoverScalarMixedLagAverage {n : ℕ} (u v : ℕ → ℝ) (W : ℝ)
    (e : Equiv.Perm (Fin n)) (x : (Fin n → ℝ)×(Fin n → ℝ)) : ℝ :=
  let p := (finRotate n).symm
  let X := crossoverFilteredInnovation p (Finset.range n) u x.1
  let Y := crossoverFilteredInnovation p (Finset.range n) v x.2
  (∑ i, X (e i)*Y i)/W

private theorem integrable_crossoverScalarMixedLag_product (u v : ℕ → ℝ)
    (e : Equiv.Perm J) (i j : J) :
    let p := (finRotate L).symm
    let X := crossoverFilteredInnovation p (Finset.range L) u
    let Y := crossoverFilteredInnovation p (Finset.range L) v
    Integrable (fun x : (J → ℝ)×(J → ℝ) ↦
      (X x.1 (e i)*Y x.2 i)*(X x.1 (e j)*Y x.2 j)) (Measure.prod μ μ) := by
  intro p X Y
  simp_rw [mul_mul_mul_comm (X _ _) (Y _ _) (X _ _) (Y _ _)]
  exact (integrable_crossoverFilteredScalar_mul u (e i) (e j)).smul_prod
    (integrable_crossoverFilteredScalar_mul v i j)

theorem integrable_sq_crossoverScalarMixedLagAverage (u v : ℕ → ℝ) (W : ℝ)
    (e : Equiv.Perm J) :
    Integrable (fun x ↦ (crossoverScalarMixedLagAverage u v W e x)^2) (Measure.prod μ μ) := by
  let p := (finRotate L).symm
  let X := crossoverFilteredInnovation p (Finset.range L) u
  let Y := crossoverFilteredInnovation p (Finset.range L) v
  have h (x : (J → ℝ)×(J → ℝ)) : (crossoverScalarMixedLagAverage u v W e x)^2=
      (∑ i, ∑ j, (X x.1 (e i)*Y x.2 i)*(X x.1 (e j)*Y x.2 j))/W^2 := by
    unfold crossoverScalarMixedLagAverage
    rw [div_pow,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum,X,Y,p]
  simp_rw [h,div_eq_mul_inv]
  exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_crossoverScalarMixedLag_product u v e i j).mul_const _

theorem integral_sq_crossoverScalarMixedLagAverage_le (u v : ℕ → ℝ) (W : ℝ)
    (e : Equiv.Perm J) :
    (∫ x, (crossoverScalarMixedLagAverage u v W e x)^2 ∂(Measure.prod μ μ))≤
      ((L:ℝ)/W^2)*(∑ h ∈ Finset.range L, |u h|)^2*(∑ h ∈ Finset.range L, |v h|)^2 := by
  let p := (finRotate L).symm
  let X := crossoverFilteredInnovation p (Finset.range L) u
  let Y := crossoverFilteredInnovation p (Finset.range L) v
  let K (i j : J) := ∫ x, X x i*X x j ∂μ
  let H (i j : J) := ∫ x, Y x i*Y x j ∂μ
  let A := ∑ h ∈ Finset.range L, |u h|
  let B := ∑ h ∈ Finset.range L, |v h|
  have hMoment := integrable_crossoverScalarMixedLag_product u v e
  have hEq : (∫ x, (crossoverScalarMixedLagAverage u v W e x)^2 ∂(Measure.prod μ μ))=
      (∑ i, ∑ j, K (e i) (e j)*H i j)/W^2 := by
    unfold crossoverScalarMixedLagAverage
    change (∫ x : (J → ℝ)×(J → ℝ), ((∑ i, X x.1 (e i)*Y x.2 i)/W)^2 ∂(Measure.prod μ μ))=_
    simp only [div_pow,integral_div]
    congr 1
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hMoment i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ ↦ hMoment i j)]
    apply Finset.sum_congr rfl
    intro j _
    change (∫ x : (J → ℝ)×(J → ℝ), (X x.1 (e i)*Y x.2 i)*(X x.1 (e j)*Y x.2 j)
      ∂(Measure.prod μ μ))=K (e i) (e j)*H i j
    simp_rw [mul_mul_mul_comm (X _ _) (Y _ _) (X _ _) (Y _ _)]
    exact integral_prod_mul («μ»:=μ) (ν:=μ) (fun x ↦ X x (e i)*X x (e j)) (fun y ↦ Y y i*Y y j)
  have hB (i j : J) : |H i j|≤B^2 :=
    (Finset.single_le_sum (f:=fun j ↦ |H i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (sum_abs_integral_crossoverFilteredScalar_mul_le v i)
  have hA (i : J) : (∑ j, |K (e i) (e j)|)≤A^2 :=
    (Equiv.sum_comp e (fun j ↦ |K (e i) j|)).le.trans
      (sum_abs_integral_crossoverFilteredScalar_mul_le u (e i))
  have hS : (∑ i, ∑ j, K (e i) (e j)*H i j)≤(L:ℝ)*(A^2*B^2) := by
    calc
      _ ≤ ∑ i, ∑ j, |K (e i) (e j)| *B^2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hB i j) (abs_nonneg _)
      _ ≤ _ := by
        simp only [← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum (g:=fun _ ↦ A^2) (fun i _ ↦ hA i)) (sq_nonneg B)).trans_eq ?_
        simp [nsmul_eq_mul,mul_assoc]
  rw [hEq]
  exact (div_le_div_of_nonneg_right hS (sq_nonneg _)).trans_eq (by
    unfold A B
    ring)

theorem sum_crossoverPinnedScalarFiltered_zero (w : ℕ → ℝ)
    (e : Equiv.Perm J) (x : J → ℝ) :
    (∑ i, crossoverFilteredInnovation e (Finset.range L) (crossoverPinnedScalarFilter L w) x i)=0 := by
  have hL : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hs : (∑ j ∈ Finset.range L, crossoverPinnedScalarFilter L w j)=0 := by
    let a := ∑ j ∈ Finset.range L, w j
    simp only [crossoverPinnedScalarFilter,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    change a-(L:ℝ)*(a/L)=0
    field_simp
    ring
  unfold crossoverFilteredInnovation
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Equiv.sum_comp,← Finset.sum_mul,hs,zero_mul]

theorem crossoverScalarMixedLagAverage_pinned_shift_eq (w : ℕ → ℝ) (W : ℝ)
    (e : Equiv.Perm J) (c d : ℝ) (x : (J → ℝ)×(J → ℝ)) :
    let p := (finRotate L).symm
    let X := crossoverFilteredInnovation p (Finset.range L) (crossoverPinnedScalarFilter L w) x.1
    let Y := crossoverFilteredInnovation p (Finset.range L) (crossoverPinnedScalarFilter L w) x.2
    (∑ i, (X (e i)+c)*(Y i+d))/W =
      crossoverScalarMixedLagAverage (crossoverPinnedScalarFilter L w) (crossoverPinnedScalarFilter L w) W e x+
        (L:ℝ)*c*d/W := by
  intro p X Y
  have hX : (∑ i, X (e i))=0 := (Equiv.sum_comp e X).trans (sum_crossoverPinnedScalarFiltered_zero w p x.1)
  have hY : (∑ i, Y i)=0 := sum_crossoverPinnedScalarFiltered_zero w p x.2
  change (∑ i, (X (e i)+c)*(Y i+d))/W=(∑ i, X (e i)*Y i)/W+(L:ℝ)*c*d/W
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hX,hY,zero_mul,mul_zero,
    zero_add,add_zero]
  ring

theorem tendsto_crossoverPinnedScalarMixedLag_mean_square
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (q W : ℕ → ℝ)
    (hBulk : ∀ᶠ n in atTop, 0≤q n ∧ q n≤1-δ)
    (l : ℕ → ℕ) (hW : Tendsto W atTop atTop)
    (hAspect : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/W n) atTop (𝓝 τ))
    (e : (n : ℕ) → Equiv.Perm (Fin (l n+1))) :
    let L (n : ℕ) := l n+1
    let w (n : ℕ) := crossoverPinnedScalarFilter (L n) (crossoverScalarARWeight (q n) (L n))
    let ν (n : ℕ) := Measure.pi (fun _ : Fin (L n) ↦ gaussianReal 0 1)
    Tendsto (fun n ↦ ∫ x, (crossoverScalarMixedLagAverage (w n) (w n) (W n) (e n) x)^2
      ∂(Measure.prod (ν n) (ν n))) atTop (𝓝 0) := by
  intro L w ν
  let P := 24/δ^2
  have hP : 0≤P := by unfold P; positivity
  have hR := hAspect.mul (tendsto_inv_atTop_zero.comp hW)
  have hRate : Tendsto (fun n ↦ (L n:ℝ)/W n^2) atTop (𝓝 0) := by
    rw [mul_zero] at hR
    apply hR.congr
    intro n
    change ((L n:ℝ)/W n)*(W n)⁻¹=(L n:ℝ)/W n^2
    simp only [div_eq_mul_inv,mul_assoc]
    ring
  have hU := (hRate.mul_const (P^2)).mul_const (P^2)
  simp only [zero_mul] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [hBulk] with n hB
    let w₀ := crossoverScalarARWeight (q n) (L n)
    have hW₀ : (∑ j ∈ Finset.range (L n), |w₀ j|)≤12/δ^2 := by
      simpa only [Nat.Ico_zero_eq_range,pow_zero,mul_one] using
        sum_abs_crossoverScalarARWeight_tail_le hB.1 hδ hδ₁ hB.2 (Nat.succ_pos _) (Nat.zero_le (L n))
    have hW₁ : (∑ j ∈ Finset.range (L n), |w n j|)≤P :=
      (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos _) w₀).trans
        ((mul_le_mul_of_nonneg_left hW₀ (by norm_num)).trans_eq (by unfold P; ring))
    let : NeZero (L n) := ⟨Nat.succ_ne_zero _⟩
    refine (integral_sq_crossoverScalarMixedLagAverage_le (w n) (w n) (W n) (e n)).trans ?_
    have hW₂ := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ abs_nonneg (w n j)) hW₁ 2
    gcongr

end NHBandPoisson
