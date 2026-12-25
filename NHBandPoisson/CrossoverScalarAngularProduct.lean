module

public import NHBandPoisson.CrossoverRankOneRegularRadials

/-! After the exact scalar radial substitutions, the ordinary
angular product has the reference exponent (16.2), with an error
bounded uniformly in the number of regular sites. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem norm_crossoverComplex_prod_sub_one_le_exp {J : Type*} (I : Finset J) (u : J → ℂ) :
    ‖(∏ i ∈ I, u i)-1‖≤Real.exp (∑ i ∈ I, ‖u i-1‖)-1 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Real.exp_add]
    let v := ∏ j ∈ I, u j
    let a := ‖u i-1‖
    let s := ∑ j ∈ I, ‖u j-1‖
    have hu : ‖u i‖≤1+a := by
      have h := norm_add_le (1:ℂ) (u i-1)
      simpa only [add_sub_cancel,add_comm (1:ℂ) (u i),norm_one] using h
    have hA : 1+a≤Real.exp a := Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _)
    have hV : ‖v-1‖≤Real.exp s-1 := ih
    calc
      _ = ‖u i*(v-1)+(u i-1)‖ := by congr 1; ring
      _ ≤ ‖u i‖*‖v-1‖+a := by simpa only [norm_mul] using norm_add_le (u i*(v-1)) (u i-1)
      _ ≤ (1+a)*(Real.exp s-1)+a := by
        exact add_le_add (mul_le_mul hu hV (norm_nonneg _) (by positivity)) le_rfl
      _ = (1+a)*Real.exp s-1 := by ring
      _ ≤ Real.exp a*Real.exp s-1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _)) _

def crossoverRankOneAngularLogWeight (W q : ℝ) (T : ℂ) : ℂ :=
  (W:ℂ)*(Complex.log T+(q:ℂ)*(T⁻¹-1))-Complex.log T

def crossoverRankOneRadialCommonFactor (n : ℕ) (q : ℝ) : ℂ :=
  let W := (n+1:ℝ)
  (n.factorial:ℂ)*(W:ℂ)⁻¹^n*Complex.exp ((W:ℂ)*(q:ℂ))

theorem crossoverRankOneRadialReference_eq_angularLogWeight (n : ℕ) (q : ℝ) (T : ℂ)
    (hT : T≠0) :
    let W := (n+1:ℝ)
    (n.factorial:ℂ)*(W:ℂ)⁻¹^n*T^n*Complex.exp ((W:ℂ)*(q:ℂ)/T)=
      crossoverRankOneRadialCommonFactor n q*Complex.exp (crossoverRankOneAngularLogWeight W q T) := by
  intro W
  have hW : (W:ℂ)=(n:ℂ)+1 := by unfold W; push_cast; rfl
  have he : crossoverRankOneAngularLogWeight W q T=
      ((n:ℂ)*Complex.log T+(W:ℂ)*(q:ℂ)/T)-(W:ℂ)*(q:ℂ) := by
    unfold crossoverRankOneAngularLogWeight
    rw [hW,div_eq_mul_inv]
    ring
  rw [he,Complex.exp_sub,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log hT]
  unfold crossoverRankOneRadialCommonFactor
  change _ = (n.factorial:ℂ)*(W:ℂ)⁻¹^n*Complex.exp ((W:ℂ)*(q:ℂ))*
    (T^n*Complex.exp ((W:ℂ)*(q:ℂ)/T)/Complex.exp ((W:ℂ)*(q:ℂ)))
  field_simp [Complex.exp_ne_zero]

set_option maxHeartbeats 3200000 in
theorem exists_crossoverRankOneRadialProduct_regular {q₀ : ℝ} (hq₀ : 0≤q₀) (hq₁ : q₀<1) :
    ∃ η r C : ℝ, 0<η ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {q : ℝ}, 0≤q → q≤q₀ →
      ∀ {J : Type} [Fintype J] (p x : J → ℝ), (∀ i, |p i|+|x i|≤η) →
      let W := (n+1:ℝ)
      let T i := crossoverRankOneAngularFactor (p i) (x i)
      let M i := crossoverRankOneRadialMoment n 0 W (q:ℂ) (T i)
      ‖(∏ i, M i)/((crossoverRankOneRadialCommonFactor n q)^(Fintype.card J)*
        Complex.exp (∑ i, crossoverRankOneAngularLogWeight W q (T i)))-1‖≤
        Real.exp ((Fintype.card J:ℝ)*C*r^(n+1))-1 := by
  obtain ⟨δ,r,C,hδ,hr,hr',hC,N,H⟩ := exists_crossoverRankOneRadialMoments_regular hq₀ hq₁
  refine ⟨min δ 1,r,C,lt_min hδ zero_lt_one,hr,hr',hC,N,?_⟩
  intro n hn q hq hq' J hJ p x hPx W T M
  let K (i : J) := crossoverRankOneRadialCommonFactor n q*Complex.exp (crossoverRankOneAngularLogWeight W q (T i))
  have h₀ (i : J) : T i≠0 := by
    have h := (norm_crossoverRankOneAngularFactor_sub_one_le (p i) (x i)).trans
      (div_le_div_of_nonneg_right ((hPx i).trans (min_le_right _ _)) (by norm_num))
    intro he
    change ‖T i-1‖≤1/3 at h
    norm_num [he] at h
  have hPt (i : J) : ‖M i/K i-1‖≤C*r^(n+1) := by
    have hK := crossoverRankOneRadialReference_eq_angularLogWeight n q (T i) (h₀ i)
    have h := (H n hn hq hq' ((hPx i).trans (min_le_left _ _))).1
    change ‖M i/((n.factorial:ℂ)*(W:ℂ)⁻¹^n*(T i)^n*Complex.exp ((W:ℂ)*(q:ℂ)/(T i)))-1‖≤_ at h
    exact (by rw [hK] at h; exact h)
  have hProd : (∏ i, K i)=(crossoverRankOneRadialCommonFactor n q)^(Fintype.card J)*
      Complex.exp (∑ i, crossoverRankOneAngularLogWeight W q (T i)) := by
    simp only [K,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Complex.exp_sum]
  rw [← hProd,← Finset.prod_div_distrib]
  apply (norm_crossoverComplex_prod_sub_one_le_exp Finset.univ _).trans
  apply sub_le_sub_right (Real.exp_le_exp.mpr ?_)
  calc
    _ ≤ ∑ _ : J, C*r^(n+1) := Finset.sum_le_sum (fun i _ ↦ hPt i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end NHBandPoisson
