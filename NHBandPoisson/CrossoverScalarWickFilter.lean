module

public import NHBandPoisson.CrossoverWickTripleExpansion
public import NHBandPoisson.CrossoverWickFilterTail
public import NHBandPoisson.CrossoverScalarCubic

/-! The scalar action cubic is an antisymmetric difference of
filtered innovation Wick sums, including in the presence of a
common shift of all the increments. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def crossoverFilteredInnovation (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ)
    (x : I → ℝ) (i : I) : ℝ :=
  ∑ j ∈ S, w j*x ((e^j) i)

def crossoverFilteredWickSum (e : Equiv.Perm I) (S : Finset ℕ) (w : ℕ → ℝ)
    (a : Fin 3 → ℕ) (x : I → ℝ) : ℝ :=
  ∑ j ∈ S ×ˢ (S ×ˢ S), w j.1*w j.2.1*w j.2.2 *
    crossoverNormalizedShiftedWickSum e ![j.1+a 0,j.2.1+a 1,j.2.2+a 2] x

private theorem crossoverFilteredWickSum_eq_sum (e : Equiv.Perm I) (S : Finset ℕ)
    (w : ℕ → ℝ) (a : Fin 3 → ℕ) (x : I → ℝ) :
    crossoverFilteredWickSum e S w a x =
      (Real.sqrt (Fintype.card I))⁻¹ * ∑ i,
        ∑ j ∈ S ×ˢ (S ×ˢ S), w j.1*w j.2.1*w j.2.2 *
          crossoverShiftedWickTriple e ![j.1+a 0,j.2.1+a 1,j.2.2+a 2] i x := by
  unfold crossoverFilteredWickSum crossoverNormalizedShiftedWickSum
  simp_rw [mul_left_comm (w _*w _*w _) (Real.sqrt _ )⁻¹,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem crossoverFilteredScalarCubic_eq_wick (e : Equiv.Perm I) (S : Finset ℕ)
    (w : ℕ → ℝ) (q d : ℝ) (x : I → ℝ) :
    let y := crossoverFilteredInnovation e S w x
    (Real.sqrt (Fintype.card I))⁻¹ * (∑ i, crossoverScalarActionCubic q (y (e i)+d) (y i+d)) =
      (crossoverFilteredWickSum e S w ![1,0,0] x -
        crossoverFilteredWickSum e S w ![0,1,1] x)/54 := by
  intro y
  let κ := (Real.sqrt (Fintype.card I))⁻¹
  let C (i j : I) := crossoverInnovationContraction S w (fun l ↦ (e^l) i) (fun l ↦ (e^l) j)
  have hSym (i j : I) : C i j=C j i := by
    unfold C crossoverInnovationContraction
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [eq_comm (a := (e^l) i),mul_comm (w l) (w k)]
  have hComm (l : ℕ) (i : I) : (e^l) (e i)=e ((e^l) i) :=
    congrArg (fun σ : Equiv.Perm I ↦ σ i) ((Commute.refl e).pow_left l).eq
  have hInv (i j : I) : C (e i) (e j)=C i j := by
    simp only [C,crossoverInnovationContraction,hComm,Equiv.apply_eq_iff_eq]
  let R (a : Fin 3 → ℕ) (i : I) := ∑ j ∈ S ×ˢ (S ×ˢ S), w j.1*w j.2.1*w j.2.2 *
      crossoverShiftedWickTriple e ![j.1+a 0,j.2.1+a 1,j.2.2+a 2] i x
  have hR (a : Fin 3 → ℕ) (i : I) :
      let u := (e^(a 0)) i
      let v := (e^(a 1)) i
      let z := (e^(a 2)) i
      R a i = y u*y v*y z-(C u v*y z+C u z*y v+C v z*y u) := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (sum_crossoverWickTriple_innovations S w
      (fun j ↦ (e^j) ((e^(a 0)) i)) (fun j ↦ (e^j) ((e^(a 1)) i))
      (fun j ↦ (e^j) ((e^(a 2)) i)) x)
    apply congrArg (fun u : Fin 3 → I ↦ w j.1*w j.2.1*w j.2.2*crossoverWickTriple u x)
    funext k
    fin_cases k <;> simp [pow_add,Equiv.Perm.mul_apply]
  let B (i : I) := (C i i-2*C (e i) i)*y i
  have hDiff (i : I) :
      R ![1,0,0] i-R ![0,1,1] i =
        y (e i)*(y i)^2-y i*(y (e i))^2 + (B i-B (e i)) := by
    rw [hR,hR]
    change y (e i)*y i*y i-(C (e i) i*y i+C (e i) i*y i+C i i*y (e i)) -
      (y i*y (e i)*y (e i)-(C i (e i)*y (e i)+C i (e i)*y (e i)+C (e i) (e i)*y i)) = _
    simp only [B,hInv,hSym i (e i)]
    ring
  have hMixed : (∑ i, crossoverScalarActionCubic q (y (e i)) (y i)) =
      (∑ i, (y (e i)*(y i)^2-y i*(y (e i))^2))/54 := by
    simp only [crossoverScalarActionCubic_expand,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_sub_distrib,Equiv.sum_comp e (fun i ↦ (y i)^3),sub_self,mul_zero,zero_add]
    ring
  rw [sum_crossoverScalarActionCubic_add,hMixed,crossoverFilteredWickSum_eq_sum,
    crossoverFilteredWickSum_eq_sum,← mul_sub,← Finset.sum_sub_distrib]
  change κ*((∑ i, (y (e i)*(y i)^2-y i*(y (e i))^2))/54) =
    κ*(∑ i, (R ![1,0,0] i-R ![0,1,1] i))/54
  simp only [hDiff,Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp e B,sub_self,add_zero]
  ring

theorem crossoverFilteredWickSum_sub_truncated (e : Equiv.Perm I) (w : ℕ → ℝ)
    (a : Fin 3 → ℕ) (x : I → ℝ) {n m : ℕ} (hm : m ≤ n) :
    crossoverFilteredWickSum e (Finset.range n) w a x -
      crossoverFilteredWickSum e (Finset.range m) w a x =
      ∑ j ∈ crossoverDiscardedWickLags n m, w j.1*w j.2.1*w j.2.2 *
        crossoverNormalizedShiftedWickSum e ![j.1+a 0,j.2.1+a 1,j.2.2+a 2] x := by
  let R := Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)
  let p (j : ℕ × ℕ × ℕ) := m ≤ j.1 ∨ m ≤ j.2.1 ∨ m ≤ j.2.2
  have hT : R.filter (fun j ↦ ¬p j) =
      Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m) := by
    ext j
    simp only [R,p,Finset.mem_filter,Finset.mem_product,Finset.mem_range,not_or,not_le]
    omega
  let f (j : ℕ × ℕ × ℕ) := w j.1*w j.2.1*w j.2.2 *
    crossoverNormalizedShiftedWickSum e ![j.1+a 0,j.2.1+a 1,j.2.2+a 2] x
  have h := Finset.sum_filter_add_sum_filter_not R p f
  rw [hT] at h
  change (∑ j ∈ R, f j) - (∑ j ∈ Finset.range m ×ˢ (Finset.range m ×ˢ Finset.range m), f j) =
    ∑ j ∈ R.filter p, f j
  linarith only [h]

theorem crossoverScalarAR_innovation_mulVec_eq_filtered {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → ℝ) :
    (cyclicGaussianInnovationMatrix (crossoverScalarARScale q) (crossoverScalarARParameter q) 1 n
      *ᵥ x) = crossoverFilteredInnovation (finRotate n).symm (Finset.range n)
        (crossoverScalarARWeight q n) x := by
  have hPow (j : ℕ) : (ginibreCyclicShiftMatrix n)^j *ᵥ x =
      x ∘ ((finRotate n).symm^j : Equiv.Perm (Fin n)) := by
    change (Matrix.permMatrixHom (R := ℝ) (finRotate n))^j *ᵥ x = _
    rw [← map_pow]
    change Equiv.Perm.permMatrix ℝ ((finRotate n)^j)⁻¹ *ᵥ x = _
    rw [Matrix.permMatrix_mulVec]
    exact congrArg (fun p : Equiv.Perm (Fin n) ↦ x ∘ p) (inv_pow (finRotate n) j).symm
  rw [crossoverScalarAR_innovation_eq_filter hq hδ hδ₁ hbulk hn,Matrix.sum_mulVec]
  ext i
  simp [Matrix.smul_mulVec,hPow,crossoverFilteredInnovation,Finset.sum_apply,smul_eq_mul]

/-- The normalized cyclic sum of the scalar cubic differs from the
same cubic of the lag-truncated reference by a uniformly small
mean square. Both fields can be shifted by arbitrary common
coordinate means, including the winding correction. -/
theorem integral_sq_crossoverScalarFilteredCubic_truncate_le {q δ : ℝ} (hq : 0 ≤ q)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ) {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n) (e : Equiv.Perm (Fin n)) (d₁ d₂ : (Fin n → ℝ) → ℝ) :
    let w := crossoverScalarARWeight q n
    let f (k : ℕ) (d : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
      let y := crossoverFilteredInnovation e (Finset.range k) w x
      (Real.sqrt n)⁻¹ * ∑ i, crossoverScalarActionCubic q (y (e i)+d x) (y i+d x)
    (∫ x, (f n d₁ x-f m d₂ x)^2 ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) ≤
      (2/9)*(12/δ^2)^6*(1-δ/2)^(2*m) := by
  intro w f
  let D := crossoverDiscardedWickLags n m
  let c (j : ℕ × ℕ × ℕ) := w j.1*w j.2.1*w j.2.2
  let a (j : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![j.1+1,j.2.1+0,j.2.2+0]
  let b (j : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![j.1+0,j.2.1+1,j.2.2+1]
  let A := Sum.elim a b
  let C := Sum.elim (fun j ↦ c j/54) (fun j ↦ -(c j/54))
  have hEq (x : Fin n → ℝ) : f n d₁ x-f m d₂ x =
      ∑ j ∈ D.disjSum D, C j*crossoverNormalizedShiftedWickSum e (A j) x := by
    have hf (k : ℕ) (d : (Fin n → ℝ) → ℝ) :
        f k d x = (crossoverFilteredWickSum e (Finset.range k) w ![1,0,0] x -
          crossoverFilteredWickSum e (Finset.range k) w ![0,1,1] x)/54 := by
      simpa only [Fintype.card_fin] using
        crossoverFilteredScalarCubic_eq_wick e (Finset.range k) w q (d x) x
    rw [hf,hf,← sub_div,sub_sub_sub_comm,
      crossoverFilteredWickSum_sub_truncated e w _ x hm,
      crossoverFilteredWickSum_sub_truncated e w _ x hm,Finset.sum_disjSum]
    change ((∑ j ∈ D, c j*crossoverNormalizedShiftedWickSum e (a j) x) -
      (∑ j ∈ D, c j*crossoverNormalizedShiftedWickSum e (b j) x))/54 =
      (∑ j ∈ D, (c j/54)*crossoverNormalizedShiftedWickSum e (a j) x) +
      (∑ j ∈ D, -(c j/54)*crossoverNormalizedShiftedWickSum e (b j) x)
    rw [sub_div]
    simp only [Finset.sum_div,neg_mul,Finset.sum_neg_distrib,← sub_eq_add_neg]
    apply congrArg₂ (· - ·) <;> exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  simp_rw [hEq]
  refine (integral_sq_crossoverWeightedWickSum_le (D.disjSum D) e A C).trans ?_
  let K := 12/δ^2
  let r := 1-δ/2
  have hF : (∑ j ∈ Finset.range n, |w j|) ≤ K := by
    simpa [K,w,Nat.Ico_zero_eq_range] using
      sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hbulk hn (Nat.zero_le n)
  have hT : (∑ j ∈ Finset.Ico m n, |w j|) ≤ K*r^m :=
    sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ₁ hbulk hn hm
  have hAbs : (∑ j ∈ D, |c j|) ≤ 3*K^3*r^m := by
    refine (sum_abs_crossoverDiscardedWickLags_le w n m).trans ?_
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hF 2)
        (by norm_num)) hT (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hC : (∑ j ∈ D.disjSum D, |C j|) ≤ K^3*r^m/9 := by
    simp only [Finset.sum_disjSum,C,Sum.elim_inl,Sum.elim_inr,abs_neg,abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ 54 by norm_num),← Finset.sum_div]
    linarith only [hAbs]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC 2) (by norm_num)).trans_eq ?_
  rw [show 2*m=m*2 by omega,pow_mul]
  change 18*(K^3*r^m/9)^2 = (2/9)*K^6*(r^m)^2
  ring

end NHBandPoisson
