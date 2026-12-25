module

public import NHBandPoisson.RevisedOpenCutScale

/-! On a controlled table with good increments all three vertex shares,
the free row count and every unreserved cell pass the sharp cutoffs.
The current is zero, so the cell bound uses the column depth. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {δ θ T : ℝ} {z : ℂ} {y : Fin n → ℝ} {x : Config W (n+1)}

def rejection (W : ℕ) (z : ℂ) (y : Fin n → ℝ) (θ T : ℝ) (l : Fin (n+1) → Fin W) :=
  excluded W (threshold W θ (8*T)) (retained W n θ (8*T)) (z,profileMass y,fun i ↦ (l i).val)

theorem rejection_unit (l : Fin (n+1) → Fin W) (B : Table (Fin (n+1))) :
    0≤rejection W z y θ T l B ∧ rejection W z y θ T l B≤1 := by
  refine ⟨excluded_nonneg _ _,sub_le_self _ ?_⟩
  exact Set.indicator_nonneg (fun _ _ ↦ sharp_nonneg _ _ _ _) _

theorem zero_current (hn : 3≤n+1) (hx : x∈carrier OpenAdjacent W)
    (i j : Fin (n+1)) (hij : OpenAdjacent i j) :
    (x.2 i j:ℝ)=x.2 j i := by
  have h := open_flux hn hx i j (openAdjacent_adjacent hij)
  simp only [zero_mul] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem removed_bound (r : Fin (n+1) → Fin (n+1)) (B : Table (Fin (n+1)))
    (i j : Fin (n+1)) : |(remove r B i j:ℝ)-B i j| ≤ 1 := by
  have hm : remove r B i j ≤ B i j ∧ B i j≤remove r B i j+1 := by
    unfold remove
    split <;> omega
  have h₁ : (remove r B i j:ℝ) ≤ B i j := by exact_mod_cast hm.1
  have h₂ : (B i j:ℝ) ≤ remove r B i j+1 := by exact_mod_cast hm.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem rejection_zero (hc : CutScale δ θ T) (h : Ready W δ (‖z‖^2)) (hδ' : δ≤1)
    (hn : 3≤n+1) (hx : x∈carrier OpenAdjacent W) (hy : y∉badProfile W n θ T)
    (hv : Controlled OpenAdjacent W (pathEnds n) (pathCost δ)
      (admissibleCost δ) (energy (‖z‖^2) x)) (r : Fin (n+1) → Fin (n+1)) :
    rejection W z y θ T x.1 (remove r x.2)=0 := by
  let ω : Position n := (z,profileMass y,fun i ↦ (x.1 i).val)
  have hi : openPathMassLogIncrements ω.2.1=y := pathLogMassIncrements_pinnedProfileMass y
  have hw := h.scales.width
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr hw
  have he (i) : 0≤energy (‖z‖^2) x i := rowCost_nonneg
  have hs : ω∈retained W n θ (8*T) := by
    intro i
    have hg (j) : |openPathMaskedShare (openPathMassLogIncrements ω.2.1) i j-1/3|≤
        envelope (columnEta W) θ (8*T) i := by rw [hi];exact good_share hc.toProfileScale hy i j
    refine ⟨hg 0,hg 2,hg 1,?_⟩
    have hh := hc.deviation h hδ' he hn hv i
      (rowCost_forced hw (‖z‖^2) (x.1 i).val (row x.2 i))
    have ht := hc.threshold_one h i
    have ht' : (raw W ω).t i-(1-(raw W ω).q)= -((x.1 i).val-W*‖z‖^2)/W := by
      change ((W-(x.1 i).val:ℕ):ℝ)/W-(1-‖z‖^2)=_
      rw [Nat.cast_sub (x.1 i).isLt.le]
      field_simp
      ring
    rw [ht',abs_div,abs_neg,abs_of_pos hW,div_le_iff₀ hW]
    unfold threshold envelope at hh ht
    unfold envelope
    linarith only [hh,ht]
  have hb : sharp OpenAdjacent (raw W ω).m (threshold W θ (8*T)) (remove r x.2)=1 := by
    apply ite_eq_left
    intro i j hij
    have ht := hc.threshold_one h j
    have hh := hc.deviation h hδ' he hn hv j
      (energy_cell hw (‖z‖^2) x (adjacent_symm (openAdjacent_adjacent hij)))
    refine (abs_sub_le (remove r x.2 i j:ℝ) (x.2 i j:ℝ) _).trans ?_
    rw [zero_current hn hx i j hij]
    have he' : |(remove r x.2 i j:ℝ)-x.2 j i|≤1 := by
      rw [← zero_current hn hx i j hij]
      exact removed_bound _ _ _ _
    change _+|(x.2 j i:ℝ)-W*(1-‖z‖^2)/3|≤_
    unfold threshold envelope at ht hh ⊢
    linarith only [ht,hh,he']
  change 1-(retained W n θ (8*T)).indicator (fun v ↦
    sharp OpenAdjacent (raw W v).m (threshold W θ (8*T)) (remove r x.2)) ω=0
  rw [Set.indicator_of_mem hs,hb,sub_self]

end NHBandPoisson.RevisedOpen
