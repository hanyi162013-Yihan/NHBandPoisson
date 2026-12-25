module

public import NHBandPoisson.RevisedRingConcentration
public import NHBandPoisson.RevisedRingExit
public import NHBandPoisson.RevisedRingOwners
public import NHBandPoisson.RevisedOpenNormalizeTable

/-! Translate the energy bound back to the exact sharp window. Removing
the designated unit can shift a transverse count by at most one. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {δ T : ℝ} {z : ℂ} {r : Fin n → Fin n}
  {h : (Fin n → Fin W) → ℝ} {x : Config W n}

def countRadius (δ : ℝ) := energyCap δ + 1

def rejected (W : ℕ) (z : ℂ) (T : ℝ) (l : Fin n → ℕ) (B : Table (Fin n)) :=
  if ∀ i, |(l i:ℝ)-W*‖z‖^2| ≤ T*columnEta W*W then
    1 - innerMask W z T (columnEta W) B
  else 1

omit [NeZero n] in
theorem rejected_le (W : ℕ) (z : ℂ) (T : ℝ) (l : Fin n → ℕ) (B : Table (Fin n)) :
    rejected W z T l B ≤ 1 := by
  unfold rejected
  split
  · exact sub_le_self _ (sharp_nonneg _ _ _ _)
  · exact le_rfl

theorem cell_deviation {q e u : ℝ} (hs : CountScales W δ q)
    (he : e ≤ energyCap δ * Real.log (2*(W:ℝ))) (hu : u^2 ≤ e*W) :
    |u| + 1 ≤ countRadius δ * columnEta W * W := by
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr hs.base.width
  have hc := energyCap_one hs.base.positive
  have hl := hs.base.log
  have hη : 0 ≤ columnEta W := Real.sqrt_nonneg _
  have heq : columnEta W ^ 2 * (W:ℝ) = Real.log (2*(W:ℝ)) := by
    rw [columnEta,Real.sq_sqrt (div_nonneg (zero_le_one.trans hl) hw.le),div_mul_cancel₀ _ hw.ne']
  have h₁ : 1 ≤ columnEta W * W := by
    exact (div_le_iff₀ hw).mp (by rw [one_div]; exact columnInv_le_eta hs.base.width hl)
  have h₂ : |u| ≤ energyCap δ * columnEta W * W := by
    have hc₀ : 0 ≤ energyCap δ := zero_le_one.trans hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,show (energyCap δ)^2*columnEta W^2*(W:ℝ)^2 =
      (energyCap δ)^2*(columnEta W^2*W)*W by ring,heq]
    exact (hu.trans (mul_le_mul_of_nonneg_right he hw.le)).trans (by
      have hl₀ := zero_le_one.trans hl
      gcongr
      exact le_self_pow₀ hc (by decide : (2:ℕ)≠0))
  unfold countRadius
  linarith only [h₁,h₂]

theorem rejected_zero (hs : CountScales W δ (‖z‖^2))
    (he : ∀ i,energy (‖z‖^2) x i ≤ energyCap δ * Real.log (2*(W:ℝ))) (r : Fin n → Fin n) :
    rejected W z (countRadius δ) (fun i ↦ (x.1 i).val) (remove r x.2) = 0 := by
  have hw := hs.base.width
  have hf (i) : |((x.1 i).val:ℝ)-W*‖z‖^2| ≤ countRadius δ*columnEta W*W :=
    (le_add_of_nonneg_right zero_le_one).trans
      (cell_deviation hs (he i) (rowCost_forced hw _ _ _))
  have hB (i j) (hij : Adjacent i j) :
      |(remove r x.2 i j:ℝ) - W*(1-‖z‖^2)/3| ≤ innerRadius (n:=n) W (countRadius δ) (columnEta W) j := by
    have hh := cell_deviation hs (he i) (energy_cell hw _ x hij)
    have hm : |(remove r x.2 i j:ℝ)-(x.2 i j:ℝ)| ≤ 1 := by
      have h₁ : remove r x.2 i j ≤ x.2 i j := Nat.sub_le _ _
      have h₂ : x.2 i j ≤ remove r x.2 i j + 1 := by unfold remove; split <;> omega
      rw [abs_le]
      constructor
      · linarith only [show (x.2 i j:ℝ) ≤ (remove r x.2 i j:ℝ)+1 by exact_mod_cast h₂]
      · linarith only [show (remove r x.2 i j:ℝ) ≤ (x.2 i j:ℝ) by exact_mod_cast h₁]
    exact (abs_sub_le _ (x.2 i j:ℝ) _).trans
      ((add_le_add_left hm _).trans (by rw [add_comm]; exact hh))
  rw [rejected,ite_eq_left hf,innerMask,sharp,ite_eq_left hB,sub_self]

theorem rejected_sum (hn : 3≤n) (hn' : n≤W^2) (hs : CountScales W δ (‖z‖^2))
    (hr : ∀ i, Adjacent (r i) i) (hh : ∀ l, 0≤h l)
    (hc : ∀ l l' (S : Finset (Fin n)), (∀ i∉S,l' i=l i) → h l ≤ (W:ℝ)^(3*S.card)*h l') :
    (∑ x∈carrier Adjacent W,weight (‖z‖^2) r h x *
      rejected W z (countRadius δ) (fun i ↦ (x.1 i).val) (remove r x.2)) ≤
      2*(W:ℝ)⁻¹^5 * ∑ x∈carrier Adjacent W,weight (‖z‖^2) r h x := by
  let good (x : Config W n) := ∀ i,energy (‖z‖^2) x i ≤ energyCap δ * Real.log (2*(W:ℝ))
  classical
  refine le_trans ?_ (energy_tail hn hn' hs hr hh hc
    (filter_subset (fun x ↦ ¬good x) _) (fun x hx ↦ (mem_filter.mp hx).2))
  rw [sum_filter]
  refine sum_le_sum fun x _ ↦ ?_
  split
  · exact mul_le_of_le_one_right (weight_nonneg hs.base.nonneg r hh _) (rejected_le _ _ _ _ _)
  · next hx => rw [rejected_zero hs (not_not.mp hx) r,mul_zero]

def rowPolynomial (W : ℕ) (z : ℂ) (μ : Fin n → ℝ) (l : Fin n → Fin W) :=
  combined W z μ (fun i ↦ (l i).val)

theorem polynomial_tail (hn : 3≤n) (hn' : n≤W^2) (hs : CountScales W δ (‖z‖^2))
    {μ : Fin n → ℝ} (hm : ∀ i,0<μ i) :
    (∑ l,multiWeight (‖z‖^2) l * functional Adjacent (capacity l) (fun i ↦ capacity l i-1)
      (rejected W z (countRadius δ) (fun i ↦ (l i).val)) (rowPolynomial W z μ l)) ≤
      2*(W:ℝ)⁻¹^5 * ∑ l,multiWeight (‖z‖^2) l *
        functional Adjacent (capacity l) (fun i ↦ capacity l i-1) (fun _ ↦ 1) (rowPolynomial W z μ l) := by
  refine compare_allocations (bandShape_ring hn) (rowPolynomial W z μ)
    (fun l ↦ rejected W z (countRadius δ) (fun i ↦ (l i).val))
    (fun _ _ hd ↦ combined_assignable hd) ?_
  intro d r _ hr
  refine rejected_sum hn hn' hs hr (fun _ ↦ combined_nonneg (by omega) hm) ?_
  intro l l' S he
  exact combined_cost (by omega) hm (fun i ↦ (l i).isLt) (fun i ↦ (l' i).isLt)
    S (fun i hi ↦ congrArg Fin.val (he i hi)) d

end NHBandPoisson.RevisedRing
