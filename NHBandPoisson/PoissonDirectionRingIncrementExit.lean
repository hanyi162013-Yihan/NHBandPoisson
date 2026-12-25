module

public import NHBandPoisson.PoissonDirectionRingObservableTransfer
public import NHBandPoisson.PoissonDirectionRingIncrementProfile

/-! Use strict homogeneous inequalities before taking logarithms.
They define an open event even on a chart where some block masses vanish.
Outside the event a single positive mass forces all masses to be positive. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}


variable {W k : ℕ}

def incrementExit (t : ℝ) : OpenProfileEvent W ℓ where
  vector := {p | ∃ j, Real.exp t * blockMass p.2 j < blockMass p.2 (finRotate ℓ j) ∨
    Real.exp t * blockMass p.2 (finRotate ℓ j) < blockMass p.2 j}
  open_vector := by
    rw [ofPred_exists]
    have hm (b : Fin ℓ) : Continuous (fun p : ℂ × BandVector W ℓ ↦ blockMass p.2 b) :=
      (continuous_blockMass b).comp continuous_snd
    exact isOpen_iUnion fun j ↦ (isOpen_lt (continuous_const.mul (hm j)) (hm _)).union
      (isOpen_lt (continuous_const.mul (hm _)) (hm j))
  profile := fun _ ↦ (incrementCube ℓ t)ᶜ
  measurable_profile := measurable_snd (measurableSet_incrementCube _ _).compl

theorem increment_compatible (t : ℝ) :
    (incrementExit (W:=W) (ℓ:=k+1) t).Compatible := by
  intro z v hv
  change pinnedIncrementEquiv k (logMassProfile v) ∉ incrementCube (k+1) t ↔ _
  simp only [incrementCube,mem_ofPred_eq,not_forall,not_le]
  apply exists_congr
  intro i
  have h (a b : Fin (k+1)) :
      t < Real.log (blockMass v b) - Real.log (blockMass v a) ↔
        Real.exp t * blockMass v a < blockMass v b := by
    rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (hv a)) (hv b),
      Real.log_mul (Real.exp_pos _).ne' (hv a).ne',Real.log_exp,lt_sub_iff_add_lt]
  rw [pinnedIncrementEquiv_val,pinnedRealProfile,← logMassIncrements_eq_pinnedProfile,
    logMassIncrements,lt_abs,neg_sub,h,h]

theorem increment_smul (t : ℝ) (z : ℂ) (v : BandVector W (k+1)) {a : ℂ} (ha : a ≠ 0) :
    (z,a • v) ∈ (incrementExit t).vector ↔ (z,v) ∈ (incrementExit t).vector := by
  apply exists_congr
  intro j
  dsimp
  rw [blockMass_smul,blockMass_smul,mul_left_comm (Real.exp t),
    mul_left_comm (Real.exp t) (‖a‖^2),
    mul_lt_mul_iff_right₀ (by positivity : 0 < ‖a‖^2),
    mul_lt_mul_iff_right₀ (by positivity : 0 < ‖a‖^2)]

theorem positive_of_no_exit {t : ℝ} {z : ℂ} {v : BandVector W (k+1)}
    (h : (z,v) ∉ (incrementExit t).vector) (i : Site W (k+1)) (hi : v i ≠ 0) :
    ∀ j, 0 < blockMass v j := by
  have hpin : 0 < blockMass v i.1 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f:=fun a : Fin W ↦ ‖v (i.1,a)‖^2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i.2))
  have step (j : Fin k) : 0 < blockMass v j.castSucc ↔ 0 < blockMass v j.succ := by
    have hh : ¬(Real.exp t * blockMass v j.castSucc < blockMass v (finRotate (k+1) j.castSucc) ∨
        Real.exp t * blockMass v (finRotate (k+1) j.castSucc) < blockMass v j.castSucc) :=
      fun e ↦ h ⟨_,e⟩
    rw [finRotate_of_lt (show j.castSucc.val < k from j.isLt),not_or,not_lt,not_lt] at hh
    exact ⟨fun h₁ ↦ pos_of_mul_pos_right (h₁.trans_le hh.2) (Real.exp_nonneg _),
      fun h₁ ↦ pos_of_mul_pos_right (h₁.trans_le hh.1) (Real.exp_nonneg _)⟩
  have he (j : Fin (k+1)) : 0 < blockMass v 0 ↔ 0 < blockMass v j :=
    Fin.induction Iff.rfl (fun l ih ↦ ih.trans (step l)) j
  exact fun j ↦ (he j).mp ((he i.1).mpr hpin)

theorem increment_risk {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) (K : ℕ) :
    ∃ C > 0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → n ≤ W^2 →
      ∀ z∈bulk δ, ∀ i : Site W n,
        OpenProfileEvent.risk i (incrementExit (C*columnEta W)) z ≤
          ENNReal.ofReal (1/(W:ℝ)^K) := by
  obtain ⟨C,hC,h⟩ := profile_increment_tail (by positivity : 0 < δ/2) (by linarith) (K+1+11)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 12] with W he hW n hn hn' z hz i
  obtain ⟨m,rfl⟩ : ∃ m,W=m+2 := ⟨W-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  have hs : ((k+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ)^2 := by exact_mod_cast hn'
  refine (OpenProfileEvent.transfer hδ (K+1) hn hs i (increment_compatible _) ?_ z hz).trans ?_
  · intro x hx u hu
    simpa only [incrementExit,Nat.cast_add,Nat.cast_ofNat] using he m k rfl hn hs x hx i.1 u hu
  · apply ENNReal.ofReal_le_ofReal
    have hw : (12:ℝ) ≤ ((m+2:ℕ):ℝ) := by exact_mod_cast hW
    rw [pow_succ]
    field_simp
    exact hw


end NHBandPoisson.DirectionRing

