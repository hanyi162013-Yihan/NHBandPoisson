module

public import NHBandPoisson.CrossoverSourcePositiveDefectDistance
public import NHBandPoisson.CrossoverSourcePositiveTaperedCross

/-! Squaring the linear distance cutoff bounds the total taper price
by a constant times the defect count divided by the collar width. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators

namespace NHBandPoisson

variable {J : Type*} [DecidableEq J]

local notation "distD" => crossoverSourcePositiveDefectDistance

def crossoverSourcePositiveDefectTaper (e : Equiv.Perm J) (D : Finset J) (m : ℕ) (i : J) : ℝ :=
  (((distD e D (m+2) i-2:ℕ):ℝ)/m)^2

local notation "taper" => crossoverSourcePositiveDefectTaper

theorem crossoverSourcePositiveDefectTaper_mem_Icc (e : Equiv.Perm J) (D : Finset J) {m : ℕ}
    (hm : 0 < m) (i : J) : taper e D m i ∈ Set.Icc (0:ℝ) 1 := by
  have hd := crossoverSourcePositiveDefectDistance_le_cap e D (m+2) i
  have hNum : (((distD e D (m+2) i-2:ℕ):ℝ)) ≤ m := by exact_mod_cast (show distD e D (m+2) i-2≤m by omega)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold crossoverSourcePositiveDefectTaper
  refine ⟨sq_nonneg _,?_⟩
  simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hm'.le)
    ((div_le_one hm').mpr hNum) 2

theorem crossoverSourcePositiveDefectTaper_one_of_distance_eq_cap
    (e : Equiv.Perm J) (D : Finset J) {m : ℕ} (hm : 0 < m) (i : J)
    (h : distD e D (m+2) i=m+2) : taper e D m i=1 := by
  unfold crossoverSourcePositiveDefectTaper
  rw [h,Nat.add_sub_cancel,(div_self (by exact_mod_cast hm.ne' : (m:ℝ)≠0)),one_pow]

theorem notMem_of_crossoverSourcePositiveDefectTaper_positive
    (e : Equiv.Perm J) (D : Finset J) (m : ℕ) (i : J)
    (hi : 0 < taper e D m i ∨ 0 < taper e D m (e i)) : i ∉ D := by
  intro hD
  have h := crossoverSourcePositiveDefectDistance_eq_zero_of_mem e D (m+2) hD
  have hNext := (crossoverSourcePositiveDefectDistance_edge e D (m+2) i).2
  have h₁ : distD e D (m+2) i-2=0 := by omega
  have h₂ : distD e D (m+2) (e i)-2=0 := by omega
  unfold crossoverSourcePositiveDefectTaper at hi
  simp [h₁,h₂] at hi

private theorem crossoverSourcePositiveTaperPrice_sq_le {u v d : ℝ}
    (h : |u-v| ≤ d) : crossoverSourcePositiveTaperPrice (u^2) (v^2) ≤ 4*d^2 := by
  let B := max (u^2) (v^2)
  by_cases hB : B=0
  · unfold crossoverSourcePositiveTaperPrice
    change (u^2-v^2)^2/B ≤ _
    rw [hB,div_zero]
    positivity
  have hB' : 0<B := lt_of_le_of_ne ((sq_nonneg u).trans (le_max_left _ _)) (Ne.symm hB)
  have hD : (u-v)^2 ≤ d^2 := by
    rw [← sq_abs (u-v)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hMean : (u+v)^2 ≤ 4*B := by
    have hU : u^2 ≤ B := le_max_left _ _
    have hV : v^2 ≤ B := le_max_right _ _
    nlinarith only [hU,hV,sq_nonneg (u-v)]
  unfold crossoverSourcePositiveTaperPrice
  change (u^2-v^2)^2/B ≤ _
  apply (div_le_iff₀ hB').2
  rw [show (u^2-v^2)^2=(u-v)^2*(u+v)^2 by ring]
  exact (mul_le_mul hD hMean (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem crossoverSourcePositiveDefectTaper_edge_price_le
    (e : Equiv.Perm J) (D : Finset J) {m : ℕ} (hm : 0 < m) (i : J) :
    crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i)) ≤ 4/(m:ℝ)^2 := by
  let x := distD e D (m+2) i-2
  let y := distD e D (m+2) (e i)-2
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have h := crossoverSourcePositiveDefectDistance_edge e D (m+2) i
  have h₁ : x≤y+1 := by unfold x y; omega
  have h₂ : y≤x+1 := by unfold x y; omega
  have hAbs : |((x:ℝ)-(y:ℝ))| ≤ 1 := by
    apply abs_le.mpr
    have hh₁ : (x:ℝ)≤(y:ℝ)+1 := by exact_mod_cast h₁
    have hh₂ : (y:ℝ)≤(x:ℝ)+1 := by exact_mod_cast h₂
    constructor <;> linarith only [hh₁,hh₂]
  have hAbs' : |(x:ℝ)/m-(y:ℝ)/m| ≤ 1/(m:ℝ) := by
    rw [← sub_div,abs_div,abs_of_pos hm']
    exact div_le_div_of_nonneg_right hAbs hm'.le
  change crossoverSourcePositiveTaperPrice (((x:ℝ)/m)^2) (((y:ℝ)/m)^2) ≤ _
  exact (crossoverSourcePositiveTaperPrice_sq_le hAbs').trans_eq (by rw [div_pow,one_pow,mul_one_div])

theorem card_crossoverSourcePositiveDefectTaper_lt_one [Fintype J]
    (e : Equiv.Perm J) (D : Finset J) {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter fun i ↦ taper e D m i < 1).card ≤ (2*m+5)*D.card := by
  refine (Finset.card_le_card (t := Finset.univ.filter fun i ↦ distD e D (m+2) i < m+2) ?_).trans ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have hlt := (Finset.mem_filter.mp hi).2
    by_contra! h
    have he := le_antisymm (crossoverSourcePositiveDefectDistance_le_cap e D (m+2) i) h
    exact (lt_irrefl (1:ℝ)) ((crossoverSourcePositiveDefectTaper_one_of_distance_eq_cap e D hm i he) ▸ hlt)
  · simpa only [show 2*(m+2)+1=2*m+5 by omega] using
      card_crossoverSourcePositiveDefectDistance_lt_cap e D (m+2)

theorem sum_crossoverSourcePositiveDefectTaper_price_le [Fintype J]
    (e : Equiv.Perm J) (D : Finset J) {m : ℕ} (hm : 0 < m) :
    (∑ i, crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i))) ≤
      (8*((2*m+5:ℕ):ℝ)/(m:ℝ)^2)*D.card := by
  let s := Finset.univ.filter fun i ↦ distD e D (m+2) i < m+2
  let C := s ∪ s.map e.symm.toEmbedding
  let f (i : J) := crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i))
  have hS : s.card ≤ (2*m+5)*D.card := by
    simpa only [show 2*(m+2)+1=2*m+5 by omega] using
      card_crossoverSourcePositiveDefectDistance_lt_cap e D (m+2)
  have hC : C.card ≤ 2*((2*m+5)*D.card) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map,two_mul]
    exact Nat.add_le_add hS hS
  have hBase (i : J) (hi : i ∉ s) : taper e D m i=1 := by
    apply crossoverSourcePositiveDefectTaper_one_of_distance_eq_cap e D hm
    apply le_antisymm (crossoverSourcePositiveDefectDistance_le_cap e D _ _)
    by_contra! h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hOut (i : J) (hi : i ∉ C) : f i=0 := by
    have h₁ : i ∉ s := fun h ↦ hi (Finset.mem_union_left _ h)
    have h₂ : e i ∉ s := fun h ↦ hi (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨e i,h,e.symm_apply_apply _⟩))
    change crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i))=0
    rw [hBase _ h₁,hBase _ h₂]
    norm_num [crossoverSourcePositiveTaperPrice]
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  calc
    _ = ∑ i ∈ C, f i := (Finset.sum_subset (Finset.subset_univ C) (fun i _ ↦ hOut i)).symm
    _ ≤ ∑ _i ∈ C, 4/(m:ℝ)^2 := Finset.sum_le_sum fun i _ ↦
      crossoverSourcePositiveDefectTaper_edge_price_le e D hm i
    _ = (C.card:ℝ)*(4/(m:ℝ)^2) := by simp [nsmul_eq_mul]
    _ ≤ ((2*((2*m+5)*D.card):ℕ):ℝ)*(4/(m:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
    _ = _ := by push_cast; ring

theorem exists_sum_crossoverSourcePositiveDefectTaper_price_le_all_rings {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ {J : Type*} [Fintype J] [DecidableEq J] (e : Equiv.Perm J) (D : Finset J),
      (∑ i, crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i))) ≤ ε*D.card := by
  obtain ⟨m,hm⟩ := exists_nat_gt (56/ε+1)
  have hm₁ : 1 ≤ (m:ℝ) := le_of_lt ((lt_add_of_pos_left _ (div_pos (by norm_num) hε)).trans hm)
  have hm₀ : 0 < m := by exact_mod_cast (zero_lt_one.trans_le hm₁ : 0<(m:ℝ))
  have hEm : (56:ℝ) ≤ ε*m := by
    rw [mul_comm,← div_le_iff₀ hε]
    linarith only [hm]
  refine ⟨m,hm₀,?_⟩
  intro J _ _ e D
  refine (sum_crossoverSourcePositiveDefectTaper_price_le e D hm₀).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  apply (div_le_iff₀ (by positivity : 0<(m:ℝ)^2)).2
  have h := mul_le_mul_of_nonneg_right hEm (Nat.cast_nonneg m : 0≤(m:ℝ))
  nlinarith only [hm₁,h]

theorem exists_sum_crossoverSourcePositiveDefectTaper_price_le [Fintype J] {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ (e : Equiv.Perm J) (D : Finset J),
      (∑ i, crossoverSourcePositiveTaperPrice (taper e D m i) (taper e D m (e i))) ≤ ε*D.card := by
  obtain ⟨m,hm,h⟩ := exists_sum_crossoverSourcePositiveDefectTaper_price_le_all_rings hε
  exact ⟨m,hm,fun e D ↦ h e D⟩

end NHBandPoisson
