module

public import NHBandPoisson.KernelMultinomialLower

/-! Local row estimates in Appendix B.3. The nominal three cells include
a zero for a missing neighbor at either physical end. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedRing

def rowWeight (W : ℕ) (q : ℝ) (l : ℕ) (b : Fin 3 → ℕ) :=
  kernelPoissonWeight (W*q) l * kernelMultinomialWeight (W-l) b

def rowCost (W : ℕ) (q : ℝ) (l : ℕ) (b : Fin 3 → ℕ) :=
  (((l:ℝ)-W*q)^2 + ∑ j, ((b j:ℝ)-W*(1-q)/3)^2)/W

variable {W l : ℕ} {q δ : ℝ} {b : Fin 3 → ℕ}

theorem rowCost_nonneg : 0 ≤ rowCost W q l b := by
  unfold rowCost
  positivity

theorem rowWeight_nonneg (hq : 0≤q) : 0 ≤ rowWeight W q l b :=
  mul_nonneg (by unfold kernelPoissonWeight; positivity) (kernelMultinomialWeight_nonneg _ _)

theorem rowCost_cell (hW : 0<W) (q : ℝ) (l : ℕ) (b : Fin 3 → ℕ) (j : Fin 3) :
    ((b j:ℝ)-W*(1-q)/3)^2 ≤ rowCost W q l b * W := by
  rw [rowCost,div_mul_cancel₀ _ (by positivity)]
  exact (single_le_sum (f:=fun j ↦ ((b j:ℝ)-W*(1-q)/3)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem rowCost_forced (hW : 0<W) (q : ℝ) (l : ℕ) (b : Fin 3 → ℕ) :
    ((l:ℝ)-W*q)^2 ≤ rowCost W q l b * W := by
  rw [rowCost,div_mul_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

private theorem mgf_point {w u v W : ℝ} (hW : 0<W)
    (hu : u ∈ Set.Icc 0 W) (hv : v ∈ Set.Icc 0 W)
    (h : ∀ s, |s| ≤ 1 → w * Real.exp (s*(u-v)) ≤ Real.exp (W*s^2)) :
    w ≤ Real.exp (-(u-v)^2/(4*W)) := by
  let s := (u-v)/(2*W)
  have hs : |s| ≤ 1 := by
    unfold s
    rw [abs_div,abs_of_pos (show 0<2*W by positivity),div_le_iff₀ (by positivity),abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  refine le_trans ((le_div_iff₀ (Real.exp_pos _)).mpr (h s hs)) ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by unfold s; field_simp; ring)

theorem poisson_point (hW : 0<W) {x : ℝ} (hx : 0≤x) (h' : x≤W) (hl : l≤W) :
    kernelPoissonWeight x l ≤ Real.exp (-((l:ℝ)-x)^2/(4*W)) := by
  apply mgf_point (by positivity) ⟨by positivity,by exact_mod_cast hl⟩ ⟨hx,h'⟩
  intro s hs
  refine le_trans ?_ (truncatedPoisson_centered_expMoment_quadratic (l+1) x s W hx h' hs)
  exact single_le_sum (f:=fun k ↦ kernelPoissonWeight x k * Real.exp (s*((k:ℝ)-x)))
    (fun k _ ↦ by unfold kernelPoissonWeight; positivity) (mem_range.mpr (Nat.lt_succ_self l))

theorem multinomial_point (hW : 0<W) {a : ℕ} (ha : a≤W) (hb : ∑ j, b j=a) (j : Fin 3) :
    kernelMultinomialWeight a b ≤ Real.exp (-((b j:ℝ)-a/3)^2/(4*W)) := by
  have hj : b j ≤ a := (single_le_sum (f:=b) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans_eq hb
  have h : (a:ℝ)≤W := by exact_mod_cast ha
  apply mgf_point (by positivity) ⟨by positivity,by exact_mod_cast hj.trans ha⟩
    ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) a]⟩
  intro s hs
  refine le_trans ?_ (kernelMultinomial_centered_expMoment_quadratic a W s h hs j)
  exact single_le_sum (f:=fun c ↦ kernelMultinomialWeight a c * Real.exp (s*((c j:ℝ)-a/3)))
    (fun c _ ↦ mul_nonneg (kernelMultinomialWeight_nonneg _ _) (Real.exp_nonneg _))
    ((mem_kernelNominalRows a b).mpr hb)

theorem rowWeight_upper (hW : 0<W) (hq : 0≤q) (hq' : q≤1) (hl : l≤W) (hb : ∑ j, b j=W-l) :
    rowWeight W q l b ≤ Real.exp (-rowCost W q l b / 32) := by
  let x := (l:ℝ)-W*q
  let d (j : Fin 3) := (b j:ℝ)-W*(1-q)/3
  let c (j : Fin 3) := (b j:ℝ)-((W-l:ℕ):ℝ)/3
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j ↦ c j^2) univ_nonempty
  have he (i : Fin 3) : d i ^ 2 ≤ 2*c j^2 + 2*x^2/9 := by
    have hd : d i = c i - x/3 := by
      unfold d c x
      rw [Nat.cast_sub hl]
      ring
    rw [hd]
    linarith only [hj i (mem_univ i),sq_nonneg (c i + x/3)]
  have hsum := sum_le_sum (s:=univ) (fun i _ ↦ he i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hp := poisson_point hW (by positivity : 0≤(W:ℝ)*q)
    (mul_le_of_le_one_right (by positivity) hq') hl
  have hm := multinomial_point hW (Nat.sub_le W l) hb j
  refine (mul_le_mul hp hm (kernelMultinomialWeight_nonneg _ _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  change -(x^2)/(4*W) + -(c j^2)/(4*W) ≤ -((x^2+∑ i,d i^2)/W)/32
  field_simp
  linarith only [hsum,sq_nonneg x,sq_nonneg (c j)]

end NHBandPoisson.RevisedRing
