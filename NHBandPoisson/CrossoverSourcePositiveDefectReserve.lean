module

public import NHBandPoisson.CrossoverSourcePositiveDefectTaper
public import NHBandPoisson.CrossoverSourcePositiveDefectTaperedAction

/-! A fixed collar width and a positive strict-energy coefficient
absorb both taper charges into the Jensen reserve at the defects. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ
local notation "g" => frameMassIncrement
local notation "X" => crossoverSourcePositiveSiteCost
local notation "c" => schurScalarCoercivityConstant
local notation "K" => (12*(48*(Fintype.card I:ℝ))^2)
local notation "taper" => crossoverSourcePositiveDefectTaper

set_option maxHeartbeats 15000000 in
theorem exists_crossoverSourcePositive_defect_tapered_action_le {δ R d₀ : ℝ}
    (hδ : 0<δ) (_hR : 0≤R) (hd₀ : 0<d₀) :
    ∃ m : ℕ, 0<m ∧ ∃ θ : ℝ, 0<θ ∧
      ∀ {J : Type*} [Fintype J] [DecidableEq J] (e : Equiv.Perm J) (H : J → Mˣ) (a : ℂ) (C : M), C.trace=0 →
      ∀ (q : ℝ), 0≤q → q≤1-δ → ‖a‖^2≤1-δ → ‖a‖≤1 →
      ‖(a • (1:M)+C).det‖^2=q^Fintype.card I →
      ∀ (D : Finset J) (r : J → ℝ), (∀ i, 0≤r i ∧ r i≤R) →
      (∀ i ∈ D, d₀≤crossoverSourcePositiveLocalGap e H i) →
      (∀ i ∉ D, r i≤1/20 ∧ ‖(g e H i:M)-1‖≤r i ∧ ‖((g e H i)⁻¹:Mˣ).val-1‖≤r i) →
      let w := taper e D m
      let ψ := crossoverSourcePositiveScalarLocalAction e H (‖a‖^2)
      let J₀ := crossoverSourcePositiveLocalGap e H
      let v := crossoverSourcePositiveLocalVolume e H
      (∑ i, (if w i=1 then ψ i else (δ/4)*J₀ i))+θ*(∑ i, X e H C i)+
        (δ*d₀/8)*D.card-K*(∑ i, (r i)^4)+(‖a‖^2-q)*(∑ i, w i*((Fintype.card I:ℝ)-v i)) ≤
        ∑ i, crossoverSourcePositiveLocalAction e H (a • (1:M)+C) q i := by
  let k := (Fintype.card I:ℝ)
  have hk : 0<k := by unfold k; exact_mod_cast Fintype.card_pos (α := I)
  have hK : 0<K := by positivity [hk]
  have hc := schurScalarCoercivityConstant_pos
  let ε := δ*d₀/(16*K*(1+R^2))
  have hε : 0<ε := by unfold ε; positivity
  obtain ⟨m,hm,hPrice⟩ := exists_sum_crossoverSourcePositiveDefectTaper_price_le_all_rings hε
  let n := ((2*m+5:ℕ):ℝ)
  have hn : 0<n := by unfold n; exact_mod_cast (show 0<2*m+5 by omega)
  let B := (14/3:ℝ)*k
  have hB : 0<B := by unfold B; positivity
  let F := 1+2/(3*c)
  have hF : 0<F := by unfold F; positivity
  let θ := min (1/2:ℝ) (min (δ/(4*F)) (δ*d₀/(32*B*n)))
  have hθ : 0<θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ₁ : θ≤1/2 := min_le_left _ _
  have hθ₂ : 2*θ*F≤δ/2 := by
    have h := (le_div_iff₀ (by positivity : 0<4*F)).mp
      ((min_le_right (1/2:ℝ) _).trans (min_le_left (δ/(4*F)) (δ*d₀/(32*B*n))))
    linarith only [h]
  have hθ₃ : 2*θ*B*n≤δ*d₀/16 := by
    have h := (le_div_iff₀ (by positivity : 0<32*B*n)).mp
      ((min_le_right (1/2:ℝ) _).trans (min_le_right (δ/(4*F)) (δ*d₀/(32*B*n))))
    linarith only [h]
  refine ⟨m,hm,θ,hθ,?_⟩
  intro J _ _ e H a C hC q hq hBulk hBulk' ha hDet D r hr hGap hRegular w ψ J₀ v
  let A := Finset.univ.filter fun i ↦ w i<1
  let Q := ∑ i, (r i)^4
  let P (i : J) := crossoverSourcePositiveTaperPrice (w i) (w (e i))
  have hw (i : J) : w i ∈ Set.Icc (0:ℝ) 1 := crossoverSourcePositiveDefectTaper_mem_Icc e D hm i
  have hGood (i : J) (hi : 0<w i ∨ 0<w (e i)) : r i≤1/20 ∧
      ‖(g e H i:M)-1‖≤r i ∧ ‖((g e H i)⁻¹:Mˣ).val-1‖≤r i :=
    hRegular i (notMem_of_crossoverSourcePositiveDefectTaper_positive e D m i hi)
  have hMain := crossoverSourcePositive_tapered_action_le e H a C hC hq hδ.le hBulk hBulk' ha hDet
    hθ.le hθ₁ hθ₂ r w hw (fun i ↦ (hr i).1) hGood
  dsimp only at hMain
  have hD : D ⊆ A := by
    intro i hi
    have hw₀ : w i=0 := le_antisymm (le_of_not_gt (fun h ↦
      notMem_of_crossoverSourcePositiveDefectTaper_positive e D m i (.inl h) hi)) (hw i).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw₀ ▸ zero_lt_one⟩
  have hA : d₀*D.card ≤ ∑ i ∈ A, J₀ i := by
    calc
      _ = ∑ _i ∈ D, d₀ := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i ∈ D, J₀ i := Finset.sum_le_sum hGap
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hD (fun i _ _ ↦ crossoverSourcePositiveLocalGap_nonneg e H i)
  have hB₁ : 2*θ*B*(∑ i, (1-w i)) ≤ (δ*d₀/16)*D.card := by
    have hEach (i : J) : 1-w i ≤ if i∈A then (1:ℝ) else 0 := by
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        linarith only [(hw i).1]
      · rw [ite_eq_right hi]
        have hh : w i=1 := le_antisymm (hw i).2 (le_of_not_gt (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
        rw [hh,sub_self]
    have hOff := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun i _ ↦ hEach i
    rw [← Finset.sum_filter] at hOff
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at hOff
    change (∑ i, (1-w i)) ≤ ∑ _i ∈ A, (1:ℝ) at hOff
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hOff
    have hCard : (A.card:ℝ)≤n*D.card := by
      unfold A n w
      exact_mod_cast (card_crossoverSourcePositiveDefectTaper_lt_one e D hm)
    exact (mul_le_mul_of_nonneg_left (hOff.trans hCard) (by positivity)).trans
      ((by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hθ₃ (Nat.cast_nonneg D.card)) :
        2*θ*B*(n*D.card) ≤ (δ*d₀/16)*D.card)
  have hB₂ : K*(∑ i, (r i)^2*P i) ≤ (δ*d₀/16)*D.card := by
    have hP (i : J) : 0≤P i := div_nonneg (sq_nonneg _) ((hw i).1.trans (le_max_left _ _))
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun i _ ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr i).1 (hr i).2 2) (hP i)
    rw [← Finset.mul_sum] at h
    have h₁ := mul_le_mul_of_nonneg_left (hPrice e D) (sq_nonneg R)
    have h₂ := mul_le_mul_of_nonneg_left (h.trans h₁) hK.le
    have hConst : K*(R^2*ε)≤δ*d₀/16 := by
      unfold ε
      have hDen : 0<16*K*(1+R^2) := by positivity
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hDen]
      nlinarith only [show 0≤δ*d₀*K from by positivity]
    exact h₂.trans ((by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hConst (Nat.cast_nonneg D.card)) : K*(R^2*(ε*D.card))≤_)
  have hSplit : (∑ i, (if w i=1 then ψ i else (δ/2)*J₀ i)) =
      (∑ i, (if w i=1 then ψ i else (δ/4)*J₀ i))+(δ/4)*∑ i ∈ A, J₀ i := by
    rw [Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : w i=1
    · rw [hi]; norm_num
    · have hlt := lt_of_le_of_ne (hw i).2 hi
      simp only [hi,ite_false,hlt,ite_true]
      ring
  have hReserve := mul_le_mul_of_nonneg_left hA (show 0≤δ/4 by positivity)
  change (∑ i, (if w i=1 then ψ i else (δ/2)*J₀ i))+θ*(∑ i, X e H C i)-
    2*θ*B*(∑ i, (1-w i))-K*(Q+∑ i, (r i)^2*P i)+
    (‖a‖^2-q)*(∑ i, w i*(k-v i)) ≤ _ at hMain
  rw [hSplit] at hMain
  change (∑ i, (if w i=1 then ψ i else (δ/4)*J₀ i))+θ*(∑ i, X e H C i)+
    (δ*d₀/8)*D.card-K*Q+(‖a‖^2-q)*(∑ i, w i*(k-v i)) ≤ _
  linarith only [hMain,hReserve,hB₁,hB₂]

end NHBandPoisson
