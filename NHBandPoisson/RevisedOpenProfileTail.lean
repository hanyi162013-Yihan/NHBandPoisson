module

public import NHBandPoisson.RevisedOpenBranches

/-! Polynomial concentration of the log increments for each uncut
mark. It suffices to bound the two positive branches separately. -/

@[expose] public noncomputable section

open MeasureTheory Filter Finset
open NHBandPoisson.RevisedRing
open scoped ENNReal Topology

namespace NHBandPoisson.RevisedOpen

variable {W k n : ℕ} {δ θ T : ℝ} {z : ℂ}

def badProfile (W n : ℕ) (θ T : ℝ) :=
  {y : Fin n → ℝ | ∃ i,envelope (columnEta W) θ T i < |y i|}

theorem measurableSet_badProfile : MeasurableSet (badProfile W n θ T) := by
  unfold badProfile
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_pi_apply i))

structure ProfileScale (δ θ T : ℝ) : Prop where
  half : 1/2 ≤ θ
  lt : θ<1
  rate : 14/(14+δ/1000) ≤ θ
  constant : 41000/δ ≤ T
  log : Real.log 20 ≤ T
  one : 1≤T

theorem profileScale_exists (hδ : 0<δ) : ∃ θ T,ProfileScale δ θ T := by
  refine ⟨max (1/2) (14/(14+δ/1000)),max (41000/δ) (max (Real.log 20) 1),
    le_max_left _ _,max_lt (by norm_num) ?_,le_max_right _ _,le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem ProfileScale.mono {θ' T' : ℝ} (h : ProfileScale δ θ T) (hh : θ≤θ') (hθ' : θ'<1)
    (ht : T≤T') : ProfileScale δ θ' T' :=
  ⟨h.half.trans hh,hθ',h.rate.trans hh,h.constant.trans ht,h.log.trans ht,h.one.trans ht⟩

theorem profile_score (hW : 1<W) (hl : 1≤Real.log (2*(W:ℝ))) :
    20/(W:ℝ)+Real.sqrt (44*(10*Real.log (2*(W:ℝ)))/W) ≤ 41*columnEta W := by
  have hw := Nat.zero_lt_of_lt hW
  have h₀ : 20/(W:ℝ) ≤ 20*columnEta W := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (columnInv_le_eta hw hl) (by norm_num)
  have hlog := zero_le_one.trans hl
  have h₁ : Real.sqrt (44*(10*Real.log (2*(W:ℝ)))/W)≤21*columnEta W := by
    rw [columnEta,show (44:ℝ)*(10*Real.log (2*(W:ℝ)))/W=440*(Real.log (2*(W:ℝ))/W) by ring,
      Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) (by positivity)
  linarith

theorem profile_rate (hW : 0<W) (hn : n+1≤W^2) :
    n * ENNReal.ofReal (2*Real.exp (-(10*Real.log (2*(W:ℝ))))) ≤ ENNReal.ofReal ((W:ℝ)⁻¹^8) := by
  have hh : (n:ℝ)≤(W:ℝ)^2 := by exact_mod_cast (show n≤W^2 by omega)
  rw [← ENNReal.ofReal_natCast n,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Real.exp_neg,← Real.log_rpow (by positivity),Real.exp_log (by positivity),
    show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  linarith [sq_nonneg (W:ℝ)]

theorem branch_tail (hδ : 0<δ) (hδ' : δ≤1) (hz : z∈bulk δ)
    (hl : 1≤Real.log (2*(W:ℝ))) (h : Large W (δ/2) 1000 (columnEta W))
    (hc : ProfileScale δ θ T) (hn : n+1≤W^2) (i : Fin (n+1)) (b : Bool) :
    (∫⁻ y in badProfile W n θ T,branchWeight W i z b y) ≤
      ENNReal.ofReal ((W:ℝ)⁻¹^8) * ∫⁻ y,branchWeight W i z b y := by
  have hw := h.width
  have hw₀ := Nat.zero_lt_of_lt hw
  have hwide : 12≤δ*(W:ℝ) := by linarith [h.cells]
  let u := 10*Real.log (2*(W:ℝ))
  let g := 20/(W:ℝ)+Real.sqrt (44*u/W)
  have hg : g ≤ 41*columnEta W := profile_score hw hl
  have hu : 0≤u := by unfold u; linarith
  have hq : ‖z‖^2≤1-δ := hz
  have ht := openPathGibbs_boundaryTail_le (q:=fun _ : Fin (n+1) ↦ ‖z‖^2)
    hδ (sq_nonneg _) hq (fun _ ↦ sq_nonneg _) (fun _ ↦ by linarith) (fun _ _ ↦ rfl)
    (Nat.cast_pos.mpr hw₀) volume
    (continuous_log_growingDensityPinnedBranchPrefactor hw i b (sq_nonneg _) hδ hq hwide).measurable
    (fun e y t ↦ log_growingDensityPinnedBranchPrefactor_coordinate_sub_le hw i b
      (sq_nonneg _) hδ hq hwide y e t) hu (by positivity)
    (show g ≤ 1/4 by linarith [h.small])
  refine le_trans (lintegral_mono_set ?_) (ht.trans (mul_le_mul' (profile_rate hw₀ hn) le_rfl))
  rintro y ⟨e,he⟩
  refine ⟨e,lt_of_le_of_lt (max_le ?_ ?_) he⟩
  · have ht := hc.constant
    have hθ : 0≤θ := by linarith [hc.half]
    have hT := zero_le_one.trans hc.one
    have hη := h.pos
    unfold envelope
    calc
      _ ≤ 1000/δ*(41*columnEta W) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 41000/δ*columnEta W := by ring
      _ ≤ _ := mul_le_mul ht (le_add_of_nonneg_right (by positivity)) hη.le hT
  · have ht := zero_le_one.trans hc.one
    exact mul_le_mul hc.log ((pow_le_pow_left₀ (by positivity) hc.rate _).trans
      (le_add_of_nonneg_left h.pos.le)) (by positivity) ht

theorem mark_tail (hδ : 0<δ) (hδ' : δ≤1) (hz : z∈bulk δ)
    (hl : 1≤Real.log (2*((k+1:ℕ):ℝ))) (h : Large (k+1) (δ/2) 1000 (columnEta (k+1)))
    (hc : ProfileScale δ θ T) (hn : 0<n) (hs : n+1≤(k+1)^2) (i : Fin (n+1)) :
    (∫⁻ y in badProfile (k+1) n θ T,commonWeight (k+1) z y*ENNReal.ofReal (markedFunction k i z y)) ≤
      ENNReal.ofReal (((k+1:ℕ):ℝ)⁻¹^8) *
        ∫⁻ y,commonWeight (k+1) z y*ENNReal.ofReal (markedFunction k i z y) := by
  have hw : 12≤δ*((k+1:ℕ):ℝ) := by linarith [h.cells]
  have hm (j : Fin (k+1)) : Measurable (branchWeight (k+1) i z (decide ((0:Fin (k+1))≠j))) :=
    measurable_openPathGibbsWeight _ _
      (continuous_log_growingDensityPinnedBranchPrefactor h.width i _ (sq_nonneg _) hδ hz hw).measurable
  simp_rw [mark_branches h.width hn hδ hz hw]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun j _ ↦ hm j),lintegral_finsetSum _ (fun j _ ↦ hm j),
    mul_left_comm (ENNReal.ofReal (((k+1:ℕ):ℝ)⁻¹^8)),mul_sum (a:=ENNReal.ofReal (((k+1:ℕ):ℝ)⁻¹^8))]
  exact mul_le_mul' le_rfl (sum_le_sum fun j _ ↦ branch_tail hδ hδ' hz hl h hc hs i _)

end NHBandPoisson.RevisedOpen
