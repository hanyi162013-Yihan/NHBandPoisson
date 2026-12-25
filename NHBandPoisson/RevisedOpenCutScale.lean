module

public import NHBandPoisson.RevisedOpenMarkChange

/-! Common geometric rate and width for the log-increment and
allocation cutoffs. The one reserved cell per column is absorbed by
the remaining slack. -/

@[expose] public noncomputable section

open Filter Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {δ θ T q : ℝ}

def pathCost (δ : ℝ) := roundCost δ 0
def admissibleCost (δ : ℝ) := RevisedRing.threshold δ

theorem pathCost_pos (hδ : 0<δ) : 0≤pathCost δ := by
  unfold pathCost roundCost
  positivity

theorem admissible_unit (hδ : 0<δ) (hδ' : δ≤1) :
    0<admissibleCost δ ∧ admissibleCost δ≤1 := by
  unfold admissibleCost RevisedRing.threshold
  exact ⟨by positivity,pow_le_one₀ (by positivity) (by linarith)⟩

structure CutScale (δ θ T : ℝ) : Prop extends ProfileScale δ θ T where
  decay_le : decay (pathCost δ) (admissibleCost δ) ≤ θ^2
  energy_le : energyConstant (pathCost δ) (admissibleCost δ) ≤ T

theorem cutScale_exists (hδ : 0<δ) (hδ' : δ≤1) : ∃ θ T,CutScale δ θ T := by
  obtain ⟨θ,T,h⟩ := profileScale_exists hδ
  let K := pathCost δ
  let ε := admissibleCost δ
  have hu := decay_unit (pathCost_pos hδ) (admissible_unit hδ hδ').1
  refine ⟨max θ (Real.sqrt (decay K ε)),max T (energyConstant K ε),
    h.mono (le_max_left _ _) (max_lt h.lt ?_) (le_max_left _ _),?_,le_max_right _ _⟩
  · exact (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow];exact hu.2)
  · exact (Real.sq_sqrt hu.1.le).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)

structure Ready (W : ℕ) (δ q : ℝ) : Prop where
  large : Large W (δ/2) 1000 (columnEta W)
  scales : RoundScales W δ 0 q
  round : costFactor (pathCost δ)*Real.log (2*(W:ℝ)) ≤ admissibleCost δ*W

theorem ready_eventually (hδ : 0<δ) (hδ' : δ≤1) :
    ∀ᶠ W : ℕ in atTop,∀ q,0≤q → q≤1-δ → Ready W δ q := by
  filter_upwards [large_eventually (by positivity : 0<δ/2) (by norm_num : (0:ℝ)≤1000),
    roundScales_eventually hδ (le_refl 0),
    rounding_eventually (admissible_unit hδ hδ').1 (pathCost δ)] with W h₁ h₂ h₃ q hq hq'
  exact ⟨h₁,h₂ q hq hq',h₃⟩

theorem CutScale.threshold_one (hc : CutScale δ θ T) (h : Ready W δ q) (i : Fin (n+1)) :
    1≤threshold W θ T i := by
  have hθ : 0≤θ := by linarith [hc.half]
  have hη := h.large.pos
  unfold threshold envelope
  rw [mul_comm]
  exact h.large.linear.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (pow_nonneg hθ _)).trans
      (le_mul_of_one_le_left (by positivity) hc.one)) (by positivity))

theorem CutScale.deviation (hc : CutScale δ θ T) (h : Ready W δ q) (hδ' : δ≤1)
    {e : Fin (n+1) → ℝ} (he : ∀ i,0≤e i) (hn : 3≤n+1)
    (hv : Controlled OpenAdjacent W (pathEnds n) (pathCost δ) (admissibleCost δ) e)
    (i : Fin (n+1)) {x : ℝ} (hx : x^2≤e i*W) :
    |x| ≤ threshold W θ T i := by
  let K := energyConstant (pathCost δ) (admissibleCost δ)
  let d := pathBondDepth i
  let L := Real.log (2*(W:ℝ))
  have hl : 0≤L := zero_le_one.trans h.scales.log
  have hW : 0<(W:ℝ) := Nat.cast_pos.mpr h.scales.width
  have hC := pathCost_pos h.scales.positive
  obtain ⟨hε,hε'⟩ := admissible_unit h.scales.positive hδ'
  have hh := hv.path hn he hε hε' hC h.round hl i
  have hη := h.large.pos
  have hθ : 0≤θ := by linarith [hc.half]
  have h₁ : L=(columnEta W)^2*W := by
    rw [columnEta,Real.sq_sqrt (div_nonneg hl hW.le),div_mul_cancel₀ _ hW.ne']
  have h₂ : decay (pathCost δ) (admissibleCost δ)^d ≤ (θ^d)^2 := by
    rw [← pow_mul,mul_comm d, pow_mul]
    exact pow_le_pow_left₀ (decay_unit hC hε).1.le hc.decay_le _
  have h₃ : K≤T^2 := hc.energy_le.trans (le_self_pow₀ hc.one (by norm_num))
  have h₄ : L+decay (pathCost δ) (admissibleCost δ)^d*W≤(columnEta W+θ^d)^2*W := by
    rw [h₁,← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hη.le (pow_nonneg hθ d)]) hW.le
  have ht := hc.threshold_one h i
  apply le_of_sq_le_sq _ (zero_le_one.trans ht)
  rw [sq_abs]
  refine hx.trans (mul_le_mul_of_nonneg_right hh hW.le |>.trans ?_)
  have h₅ := mul_le_mul h₃ h₄ (by have := (decay_unit hC hε).1; positivity) (sq_nonneg T)
  refine (mul_le_mul_of_nonneg_right h₅ hW.le).trans_eq ?_
  simp only [threshold,envelope,d,mul_pow]
  ring

end NHBandPoisson.RevisedOpen
