module

public import NHBandPoisson.KernelBalancedWitness
public import NHBandPoisson.KernelMultinomialLower

/-! The balanced witness pays a polynomial probability per interior row
and an exponential factor only at the two endpoints. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W n : ℕ}

theorem kernelBalancedWitness_referenceWeight_lower (hW : 0 < W) (q : ℝ) (hq : 0 ≤ q) (hq' : q<1)
    (hA : 3 ≤ W-kernelBalancedLevel W q) :
    (Real.exp (-11)/((W : ℝ)+1)^4)^(n+1) * (1/3 : ℝ)^(W*2) ≤
      kernelFeasibleTableReferenceWeight W q (kernelBalancedWitness W n q) := by
  let L := kernelBalancedLevel W q
  let a₀ := W-L
  let A := @kernelAllocationCapacity n a₀
  let C (b : Fin (n+1)) := pathNominalRow (kernelSymmetricAllocation a₀) b
  let p := Real.exp (-2)/((W : ℝ)+1)
  let d := Real.exp (-9)/((W : ℝ)+1)^3
  let e := (1/3 : ℝ)^W
  let K := Finset.univ.filter (fun b : Fin (n+1) ↦ b=0 ∨ b=Fin.last n)
  let f (b : Fin (n+1)) : ℝ := if b∈K then e else 1
  have hL : L ≤ W-1 := kernelBalancedLevel_le hW hq hq'
  have haW : a₀≤W := Nat.sub_le _ _
  have hAW (b : Fin (n+1)) : A b≤W := (Nat.sub_le _ _).trans haW
  have hc (b : Fin (n+1)) : (∑ j : Fin 3, C b j)=A b := sum_kernelSymmetricNominalRow a₀ hA b
  have hp : p ≤ kernelPoissonWeight ((W : ℝ)*q) L := by
    refine le_trans ?_ (kernelPoissonWeight_floor_lower ((W : ℝ)*q) L (Nat.floor_le (by positivity))
      (Nat.lt_floor_add_one _).le)
    unfold p
    have hCast : (L : ℝ) ≤ W := by exact_mod_cast hL.trans (Nat.sub_le W 1)
    exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity) (add_le_add hCast le_rfl)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd1 : d≤1 := by
    unfold d
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<((W : ℝ)+1)^3)).mpr
    rw [one_mul]
    have h1 : (1 : ℝ) ≤ (W : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg W)
    exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (one_le_pow₀ h1)
  have hf (b : Fin (n+1)) : 0 ≤ f b := by unfold f e; split <;> positivity
  have hD (b : Fin (n+1)) : d*f b ≤ kernelMultinomialWeight (A b) (C b) := by
    by_cases hb : b∈K
    · unfold f
      rw [ite_eq_left hb]
      calc
        _ ≤ e := mul_le_of_le_one_left (by unfold e; positivity) hd1
        _ ≤ (1/3 : ℝ)^(A b) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hAW b)
        _ ≤ _ := kernelMultinomialWeight_ge_uniform_base _ _ (hc b)
    · unfold f
      rw [ite_eq_right hb,mul_one]
      have h0 : b≠0 := fun h ↦ hb (by simp [K,h])
      have hN : b≠Fin.last n := fun h ↦ hb (by simp [K,h])
      have hA' : A b=a₀ := by simp [A,kernelAllocationCapacity,hN]
      rw [hA']
      refine le_trans ?_ (kernelMultinomialWeight_nearBalanced_lower a₀ (C b) (by rw [hc,hA'])
        (kernelSymmetricNominalRow_nearBalanced a₀ hA b h0 hN))
      unfold d
      have ha : (a₀ : ℝ) ≤ W := by exact_mod_cast haW
      exact div_le_div₀ (Real.exp_pos _).le le_rfl (by positivity)
        (pow_le_pow_left₀ (by positivity) (add_le_add ha le_rfl) _)
  have hK : K.card≤2 := by
    have h : K ⊆ ({0,Fin.last n} : Finset (Fin (n+1))) := by
      intro b hb
      simpa [K] using hb
    refine (Finset.card_le_card h).trans ?_
    exact (Finset.card_insert_le 0 {Fin.last n}).trans_eq (by simp)
  have he : e^2 ≤ ∏ b, f b := by
    have hF : Finset.univ.filter (fun b ↦ b∈K) = K := by ext b; simp
    unfold f
    rw [← Finset.prod_filter,hF,Finset.prod_const]
    exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hK
  have hpd : p*d=Real.exp (-11)/((W : ℝ)+1)^4 := by
    unfold p d
    rw [div_mul_div_comm,← Real.exp_add]
    norm_num
    ring
  change _ ≤ ∏ b, kernelPoissonWeight ((W : ℝ)*q) L *
    kernelMultinomialWeight (kernelFullRowCapacity W (kernelBalancedWitness W n q).1 b) (C b)
  simp_rw [kernelBalancedWitness_capacity W q]
  calc
    _ = (p*d)^(n+1)*e^2 := by rw [hpd]; unfold e; rw [pow_mul]
    _ ≤ (p*d)^(n+1)*∏ b, f b := mul_le_mul_of_nonneg_left he (by unfold p d; positivity)
    _ = ∏ b : Fin (n+1), p*(d*f b) := by
      simp_rw [← mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun b _ ↦ mul_nonneg (by unfold p; positivity) (mul_nonneg hd (hf b)))
      intro b _
      exact mul_le_mul hp (hD b) (mul_nonneg hd (hf b))
        ((by unfold p; positivity : 0 ≤ p).trans hp)

end NHBandPoisson
