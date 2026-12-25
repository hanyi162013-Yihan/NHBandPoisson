module

public import NHBandPoisson.CrossoverRankOneRegularRadials
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! The centered radial trace on a regular angle chart has no
extensive linear angular contribution. The exponentially small
mean-radial errors contribute additively over the ring. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem sum_angularFactor_sub_one {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (y : J → ℝ) :
    (∑ i, (crossoverRankOneAngularFactor (y (e i)) (y i)-1))=
      ((2/3:ℝ)*(∑ i, (Real.cos (y i)-1)):ℝ) := by
  let a (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)
  let b (x : ℝ) := Complex.exp (-(x:ℂ)*Complex.I)
  have hA (p x : ℝ) : crossoverRankOneAngularFactor p x-1=(a p-1)/3+(b x-1)/3 := by
    unfold a b crossoverRankOneAngularFactor
    ring
  simp only [hA,Finset.sum_add_distrib]
  rw [Equiv.sum_comp e (fun i ↦ (a (y i)-1)/3),← Finset.sum_add_distrib]
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ext
  · simp [a,b,← Complex.ofReal_cos,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
    ring
  · simp [a,b,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring

set_option maxHeartbeats 3000000 in
theorem norm_sum_crossoverRankOneEffectiveRadials_sub_flat_le {J : Type*} [Fintype J]
    (e : Equiv.Perm J) (y : J → ℝ) {q : ℝ} (hq : 0≤q) (hq' : q≤1)
    (hy : ∀ i, |y (e i)|+|y i|≤1) :
    let T (i : J) := crossoverRankOneAngularFactor (y (e i)) (y i)
    ‖∑ i, ((1-(q:ℂ)/T i)-(1-(q:ℂ)))‖≤2*∑ i, (y i)^2 := by
  intro T
  have hT (i : J) : ‖T i-1‖≤1/3 := (norm_crossoverRankOneAngularFactor_sub_one_le _ _).trans
    (div_le_div_of_nonneg_right (hy i) (by norm_num))
  have hT₀ (i : J) : 1/2≤‖T i‖ := by
    have h' := norm_add_le (T i) (1-T i)
    rw [add_sub_cancel, norm_one,norm_sub_rev] at h'
    linarith only [h',hT i]
  have hTn (i : J) : T i≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hT₀ i))
  have hE (i : J) :
      (1-(q:ℂ)/T i)-(1-(q:ℂ))=(q:ℂ)*(T i-1)-(q:ℂ)*(T i-1)^2/T i := by
    field_simp [hTn i]
    ring
  have hLinear : ‖∑ i, (q:ℂ)*(T i-1)‖≤(1/3:ℝ)*∑ i, (y i)^2 := by
    have hS : (∑ i, (T i-1))=((2/3:ℝ)*(∑ i, (Real.cos (y i)-1)):ℝ) := sum_angularFactor_sub_one e y
    rw [← Finset.mul_sum,hS,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq,
      Complex.norm_real,norm_mul,Real.norm_of_nonneg (by norm_num : 0≤(2/3:ℝ))]
    calc
      _ ≤ 1*((2/3:ℝ)*∑ i, ‖Real.cos (y i)-1‖) := by
        apply mul_le_mul hq' (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (by positivity) zero_le_one
      _ ≤ _ := by
        have h : (∑ i, ‖Real.cos (y i)-1‖)≤∑ i, (y i)^2/2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
          linarith only [Real.one_sub_sq_div_two_le_cos (x:=y i)]
        rw [← Finset.sum_div] at h
        linarith only [h]
  have hQuadratic : ‖∑ i, (q:ℂ)*(T i-1)^2/T i‖≤(8/9:ℝ)*∑ i, (y i)^2 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, (4/9:ℝ)*((y (e i))^2+(y i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hq]
        have hD : ‖T i-1‖^2≤(2/9:ℝ)*((y (e i))^2+(y i)^2) := by
          have h := pow_le_pow_left₀ (norm_nonneg _)
            (norm_crossoverRankOneAngularFactor_sub_one_le (y (e i)) (y i)) 2
          refine h.trans ?_
          nlinarith only [sq_nonneg (|y (e i)|-|y i|),sq_abs (y (e i)),sq_abs (y i)]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (hT₀ i)).trans
          (by apply (div_le_iff₀ (by norm_num : (0:ℝ)<1/2)).mpr
              nlinarith only [hD,mul_le_of_le_one_left (sq_nonneg ‖T i-1‖) hq'])
      _ = _ := by
        simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp e (fun i ↦ (y i)^2)]
        ring
  simp_rw [hE,Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans ((add_le_add hLinear hQuadratic).trans
    (by nlinarith only [Finset.sum_nonneg (fun i (_ : i∈(Finset.univ : Finset J)) ↦ sq_nonneg (y i))]))

theorem exists_crossoverRankOne_meanRadialTrace_le {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ η r : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {q : ℝ}, 0≤q → q≤q₀ →
      ∀ {J : Type} [Fintype J] (e : Equiv.Perm J) (y : J → ℝ),
      (∀ i, |y (e i)|+|y i|≤η) →
        let W := (n+1:ℝ)
        let T (i : J) := crossoverRankOneAngularFactor (y (e i)) (y i)
        let R (i : J) := crossoverRankOneRadialMoment n 1 W (q:ℂ) (T i)/
          crossoverRankOneRadialMoment n 0 W (q:ℂ) (T i)
        ‖∑ i, (R i-(1-(q:ℂ)))‖≤2*(∑ i, (y i)^2)+(Fintype.card J:ℝ)*2*r^(n+1) := by
  obtain ⟨δ,r,C,hδ,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular hq₀ hq₁
  refine ⟨min δ 1,r,lt_min hδ zero_lt_one,hr,hr',N,?_⟩
  intro n hn q hq hq' J hJ e y hy W T R
  let f (i : J) := 1-(q:ℂ)/T i
  have hPt (i : J) : ‖R i-f i‖≤2*r^(n+1) :=
    (H n hn hq hq' ((hy i).trans (min_le_left _ _))).2.2
  have hF : ‖∑ i, (f i-(1-(q:ℂ)))‖≤2*∑ i, (y i)^2 :=
    norm_sum_crossoverRankOneEffectiveRadials_sub_flat_le e y hq (hq'.trans hq₁.le)
      (fun i ↦ (hy i).trans (min_le_right _ _))
  have hRS : (∑ i, (R i-(1-(q:ℂ))))=
      (∑ i, (f i-(1-(q:ℂ))))+(∑ i, (R i-f i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    abel
  rw [hRS]
  refine (norm_add_le _ _).trans (add_le_add hF ((norm_sum_le _ _).trans ?_))
  calc
    _ ≤ ∑ _ : J, 2*r^(n+1) := Finset.sum_le_sum (fun i _ ↦ hPt i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end NHBandPoisson
