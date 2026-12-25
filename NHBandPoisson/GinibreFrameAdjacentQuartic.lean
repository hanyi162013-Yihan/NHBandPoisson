module

public import NHBandPoisson.GinibreFrameTangentQuarticTilt

/-! Clipping the size of each neighboring pair is controlled by
coordinate clipping with a constant depending only on the rank. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

private theorem min_sum_pow_le_sum_min {K : Type*} [Fintype K] [Nonempty K]
    (f : K → ℝ) (hf : ∀ j, 0≤f j) (ε : ℝ) :
    min ((∑ j, f j)^4) (ε^2*(∑ j, f j)^2) ≤
      (Fintype.card K:ℝ)^4 * ∑ j, min ((f j)^4) (ε^2*(f j)^2) := by
  classical
  let d := (Fintype.card K:ℝ)
  obtain ⟨b,hb,hMax⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset K).Nonempty) f
  have hB (j : K) : f j≤f b := by
    rw [← hMax]
    exact Finset.le_sup' f (Finset.mem_univ j)
  have hSum : (∑ j, f j)≤d*f b := by
    refine (Finset.sum_le_sum (fun j _ ↦ hB j)).trans_eq ?_
    simp [d,nsmul_eq_mul]
  have hd : 1≤d := by
    have h : 1≤Fintype.card K := Nat.succ_le_of_lt (Fintype.card_pos (α:=K))
    change (1:ℝ)≤(Fintype.card K:ℝ)
    exact_mod_cast h
  have hd₂ : d^2≤d^4 := by
    rw [show (4:ℕ)=2+2 by rfl,pow_add]
    have h : 1≤d^2 := by nlinarith only [hd,sq_nonneg (d-1)]
    exact (le_mul_of_one_le_right (sq_nonneg d) h)
  have hmin : min ((f b)^4) (ε^2*(f b)^2)≤∑ j, min ((f j)^4) (ε^2*(f j)^2) :=
    Finset.single_le_sum (f:=fun j ↦ min ((f j)^4) (ε^2*(f j)^2))
      (fun j _ ↦ le_min (by positivity) (by positivity)) hb
  calc
    _ ≤ min ((d*f b)^4) (ε^2*(d*f b)^2) := min_le_min
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hf j) hSum 4)
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hf j) hSum 2) (by positivity))
    _ ≤ d^4*min ((f b)^4) (ε^2*(f b)^2) := by
      rw [mul_min_of_nonneg _ _ (by positivity),mul_pow,mul_pow]
      exact min_le_min le_rfl (by
        calc
          _ = d^2*(ε^2*(f b)^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hd₂ (by positivity))
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

variable {k n : ℕ}
local notation "I" => Fin (n+1)
local notation "K" => GinibreHermitianComponent (k+1)
local notation "U" => (K → RingIncrements (n+1))

def ginibreFrameTangentPairSize (x : U) (i : I) : ℝ :=
  ∑ p : K, (|(x p).val i| + |(x p).val ((finRotate (n+1)).symm i)|)

def ginibreFrameTangentAdjacentQuartic (ε : ℝ) (x : U) : ℝ :=
  ∑ i : I, min ((ginibreFrameTangentPairSize x i)^4) (ε^2*(ginibreFrameTangentPairSize x i)^2)

theorem measurable_ginibreFrameTangentAdjacentQuartic (ε : ℝ) :
    Measurable (ginibreFrameTangentAdjacentQuartic (k:=k) (n:=n) ε) := by
  unfold ginibreFrameTangentAdjacentQuartic
  apply Finset.measurable_fun_sum
  intro i _
  have h (p : K) (j : I) : Measurable (fun x : U ↦ |(x p).val j|) := by
    have hRead : Measurable (fun x : U ↦ (x p).val) :=
      measurable_subtype_coe.comp (measurable_pi_apply p)
    exact continuous_abs.measurable.comp ((measurable_pi_apply j).comp hRead)
  have hSize : Measurable (fun x : U ↦ ginibreFrameTangentPairSize x i) :=
    Finset.measurable_fun_sum _ (fun p _ ↦ (h p i).add (h p ((finRotate (n+1)).symm i)))
  exact (hSize.pow_const 4).min ((hSize.pow_const 2).const_mul _)

theorem ginibreFrameTangentAdjacentQuartic_le (ε : ℝ) (x : U) :
    ginibreFrameTangentAdjacentQuartic ε x ≤
      (2*(Fintype.card K+Fintype.card K:ℝ)^4)*ginibreFrameTangentClippedQuartic ε x := by
  let d := (Fintype.card K+Fintype.card K:ℝ)^4
  let G (i : I) := ∑ p : K, min (((x p).val i)^4) (ε^2*((x p).val i)^2)
  have hPoint (i : I) : min ((ginibreFrameTangentPairSize x i)^4)
      (ε^2*(ginibreFrameTangentPairSize x i)^2) ≤ d*(G i + G ((finRotate (n+1)).symm i)) := by
    let f : K ⊕ K → ℝ := Sum.elim
      (fun p ↦ |(x p).val i|) (fun p ↦ |(x p).val ((finRotate (n+1)).symm i)|)
    have hf (j : K ⊕ K) : 0≤f j := by cases j <;> exact abs_nonneg _
    have h := min_sum_pow_le_sum_min f hf ε
    have hAbs (u : ℝ) : |u|^4=u^4 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,pow_mul,sq_abs]
    simpa only [Fintype.sum_sum_type,Fintype.card_sum,Nat.cast_add,f,Sum.elim_inl,
      Sum.elim_inr,hAbs,sq_abs,ginibreFrameTangentPairSize,Finset.sum_add_distrib,G,d] using h
  unfold ginibreFrameTangentAdjacentQuartic
  calc
    _ ≤ ∑ i, d*(G i + G ((finRotate (n+1)).symm i)) := Finset.sum_le_sum (fun i _ ↦ hPoint i)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,
        Equiv.sum_comp (finRotate (n+1)).symm G]
      have hTotal : (∑ i, G i) = ginibreFrameTangentClippedQuartic ε x := by
        unfold ginibreFrameTangentClippedQuartic
        rw [Fintype.sum_prod_type]
        rfl
      rw [hTotal]
      unfold d
      ring

set_option maxHeartbeats 3500000 in
theorem exists_integral_exp_ginibreFrameTangentAdjacentQuartic_bounds
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) {B : ℝ} (hB : 0≤B) :
    ∃ ε₀ C : ℝ, 0<ε₀ ∧ 0<C ∧
      ∀ {n : ℕ}, 3≤n+1 → ∀ {q W ε s t : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ε → ε≤ε₀ →
        |s|≤B → 0≤t → t≤B →
      let μ := ginibrePositiveFrameTangentGaussian (k+1) n q W
      let F := ginibreFrameTangentClippedRemainder (k:=k) (n:=n) ε q
      let G := ginibreFrameTangentAdjacentQuartic (k:=k) (n:=n) ε
      Integrable (fun x ↦ Real.exp (s*W*F x+t*W*G x)) μ ∧
        (∫ x, Real.exp (s*W*F x+t*W*G x) ∂μ)≤Real.exp (C*(|s|+t)*(n+1)/W) := by
  let J := GinibreHermitianComponent (k+1)
  let d := 2*(Fintype.card J+Fintype.card J:ℝ)^4
  have hd : 0≤d := by unfold d; positivity
  let M := (1+d)*B
  have hM : 0≤M := by unfold M; positivity
  obtain ⟨a,C,ha,hC,h⟩ := exists_integral_exp_ginibreFrameTangentCubicQuartic_bounds hδ hδ' k hM
  refine ⟨a,C*(1+d),ha,by positivity,?_⟩
  intro n hn q W ε s t hq hq' hW hε hCut hs ht ht' μ F G
  have hsM : |s|≤M := hs.trans (by unfold M; nlinarith only [mul_nonneg hd hB])
  have htM : d*t≤M := by
    unfold M
    nlinarith only [hB,mul_le_mul_of_nonneg_left ht' hd]
  let Dom := GinibreHermitianComponent (k+1) → RingIncrements (n+1)
  let V := ginibreFrameTangentClippedQuartic (k:=k+1) (n:=n) ε
  let f (x : Dom) := Real.exp (s*W*F x+t*W*G x)
  let g (x : Dom) := Real.exp (s*W*F x+(d*t)*W*V x)
  have hBound := h hn hq hq' hW hε hCut hsM (show 0≤d*t by positivity) htM
  have hPre := h (t:=0) hn hq hq' hW hε hCut hsM le_rfl hM
  have hExp : Integrable (fun x : Dom ↦ Real.exp (s*W*F x)) μ := by
    simpa only [zero_mul,add_zero] using hPre.1
  have hG : Measurable (fun x : Dom ↦ Real.exp (t*W*G x)) :=
    Real.continuous_exp.measurable.comp ((measurable_ginibreFrameTangentAdjacentQuartic ε).const_mul _)
  have hf : AEStronglyMeasurable f μ := by
    unfold f
    simp only [Real.exp_add]
    exact hExp.aestronglyMeasurable.mul hG.aestronglyMeasurable
  have hLe (x : Dom) : f x≤g x := by
    unfold f g
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    have hPoint : G x≤d*V x := ginibreFrameTangentAdjacentQuartic_le ε x
    exact (mul_le_mul_of_nonneg_left hPoint (mul_nonneg ht hW.le)).trans_eq (by ring)
  have hgI : Integrable g μ := hBound.1
  have hfI : Integrable f μ := hgI.mono' hf
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hLe x)
  refine ⟨hfI,(integral_mono hfI hgI hLe).trans (hBound.2.trans (Real.exp_le_exp.mpr ?_))⟩
  rw [mul_assoc C (1+d)]
  have hE : |s|+d*t≤(1+d)*(|s|+t) := by
    nlinarith only [ht,mul_nonneg hd (abs_nonneg s)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC.le) (by positivity)) hW.le

end NHBandPoisson
