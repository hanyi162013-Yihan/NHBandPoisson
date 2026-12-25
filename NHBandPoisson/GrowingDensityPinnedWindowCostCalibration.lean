module

public import NHBandPoisson.GrowingDensityPinnedTwoBufferConcentration

/-! Explicit calibration of the local comparison cost by the number
of window rows and the two prescribed cut fluxes. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

theorem growingDensityPinnedWindowMarkedEdges_card_le (κ : OpenPathEdgeAssignment n)
    (R : Finset (Fin (n+1))) : (growingDensityPinnedWindowMarkedEdges κ R).card≤2*R.card := by
  let S := growingDensityPinnedWindowMarkedEdges κ R
  let g (e : ↥S) : ↥R × Bool :=
    (⟨κ.val e.val,(Finset.mem_filter.mp e.property).2⟩,decide (κ.val e.val=e.val.castSucc))
  have hg : Function.Injective g := by
    intro e f h
    have hVal : κ.val e.val=κ.val f.val := congrArg (fun v : ↥R × Bool ↦ v.1.val) h
    have hEq : decide (κ.val e.val=e.val.castSucc)=decide (κ.val f.val=f.val.castSucc) :=
      congrArg Prod.snd h
    have hNe (u : Fin n) : u.succ≠u.castSucc := by simp [Fin.ext_iff]
    apply Subtype.ext
    rcases κ.property e.val with he|he <;> rcases κ.property f.val with hf|hf
    · exact Fin.castSucc_injective n (he.symm.trans (hVal.trans hf))
    · simp [he,hf,hNe] at hEq
    · simp [he,hf,hNe] at hEq
    · exact Fin.succ_injective n (he.symm.trans (hVal.trans hf))
  simpa [S,Fintype.card_prod,Nat.mul_comm] using Fintype.card_le_of_injective g hg

theorem growingDensityPinnedWindowBetween_card_le (e f : Fin n) :
    (growingDensityPinnedWindowBetween e f).card≤f.val-e.val := by
  let R := growingDensityPinnedWindowBetween e f
  let g (i : ↥R) : Fin (f.val-e.val) :=
    ⟨i.val.val-e.val-1,by have h := mem_growingDensityPinnedWindowBetween.mp i.property; omega⟩
  have hInj : Function.Injective g := by
    intro i j h
    have hi := mem_growingDensityPinnedWindowBetween.mp i.property
    have hj := mem_growingDensityPinnedWindowBetween.mp j.property
    have h' := congrArg Fin.val h
    change i.val.val-e.val-1=j.val.val-e.val-1 at h'
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa [R] using Fintype.card_le_of_injective g hInj

theorem growingDensityPinnedWindowBetween_boundaryCard_le (e f : Fin n) :
    (growingDensityPinnedWindowBoundaryRows (growingDensityPinnedWindowBetween e f)).card≤2 := by
  have h : growingDensityPinnedWindowBetween e f =
      Finset.univ.filter (fun i : Fin (n+1) ↦ e.succ.val ≤ i.val ∧ i.val ≤ f.castSucc.val) := by
    ext i
    simp only [mem_growingDensityPinnedWindowBetween,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.val_succ,Fin.val_castSucc]
    omega
  rw [h]
  exact growingDensityPinnedWindowBoundaryRows_card_interval_le_two e.succ f.castSucc

theorem growingDensityPinnedWindowFactorBase_ge (hW : 0<W) (q δ : ℝ) (hq : 0≤q)
    (hδ : 0<δ) (hq' : q≤1-δ) (hδW : 16≤δ*(W:ℝ)) (η : ℕ) (hη : 24*(η:ℝ)≤δ*(W:ℝ)) :
    δ/8≤growingDensityPinnedWindowFactorBase W q η := by
  let a := W-kernelBalancedLevel W q
  let b := a/3
  have ha : δ*(W:ℝ)≤(a:ℝ) := kernelBalancedUnforced_ge hW hq hδ hq'
  have hb : a≤3*b+2 := by dsimp only [b]; omega
  have hb' : (a:ℝ)≤3*(b:ℝ)+2 := by exact_mod_cast hb
  have hm : 2*η+1≤b := by
    exact_mod_cast (show 2*(η:ℝ)+1≤(b:ℝ) by linarith only [hδW,hη,ha,hb'])
  unfold growingDensityPinnedWindowFactorBase
  change δ/8≤((b-(2*η+1):ℕ):ℝ)/(W:ℝ)
  rw [Nat.cast_sub hm]
  push_cast
  exact (le_div_iff₀ (Nat.cast_pos.mpr hW)).mpr (by linarith only [hδW,hη,ha,hb'])

def growingDensityPinnedWindowComparisonExponent (W : ℕ) (q δ D : ℝ)
    (R : Finset (Fin (n+1))) (η : ℕ) : ℝ :=
  (R.card:ℝ)*(11+5*D+Real.log 9+5*Real.log ((W:ℝ)+1)) +
    ((2*R.card+1:ℕ):ℝ)*Real.log (8/δ) +
    18*(2*(η:ℝ)+3)^2/((W-kernelBalancedLevel W q-1:ℕ):ℝ)

theorem growingDensityPinnedWindowComparison_le (hW : 0<W) (κ : OpenPathEdgeAssignment n)
    (q δ D : ℝ) (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hδW : 16≤δ*(W:ℝ))
    (R : Finset (Fin (n+1))) (hR : (growingDensityPinnedWindowBoundaryRows R).card≤2)
    (η : ℕ) (hη : 24*(η:ℝ)≤δ*(W:ℝ)) :
    (Real.exp (2*D)*(1+3*(W:ℝ)))^R.card/growingDensityPinnedWindowNormalizerLower W κ q D R η ≤
      Real.exp (growingDensityPinnedWindowComparisonExponent W q δ D R η) := by
  let w := (W:ℝ)+1
  let h := R.card
  let k := 2*h+1
  let a := W-kernelBalancedLevel W q-1
  let z := 9*(2*(η:ℝ)+3)^2/(a:ℝ)
  let p := Real.exp (-11)/w^4*(Real.exp (-3*D)/3)
  let c := δ/8
  let V := Real.exp (2*D)*(3*w)
  have hw : 0<w := by unfold w; positivity
  have hc : 0<c := by unfold c; positivity
  have hc1 : c≤1 := by unfold c; linarith
  have hz : 0≤z := by unfold z; positivity
  have hp : 0<p := by unfold p; positivity
  have hBase := growingDensityPinnedWindowFactorBase_ge hW q δ hq hδ hq' hδW η hη
  have hM : c^k≤(growingDensityPinnedWindowFactorBase W q η)^((growingDensityPinnedWindowMarkedEdges κ R).card+1) := by
    calc
      _ ≤ c^((growingDensityPinnedWindowMarkedEdges κ R).card+1) :=
        pow_le_pow_of_le_one hc.le hc1 (Nat.add_le_add_right (growingDensityPinnedWindowMarkedEdges_card_le κ R) 1)
      _ ≤ _ := pow_le_pow_left₀ hc.le hBase _
  have hB : Real.exp (-z*2)≤Real.exp (-z*((growingDensityPinnedWindowBoundaryRows R).card:ℝ)) := by
    have hR' : ((growingDensityPinnedWindowBoundaryRows R).card:ℝ)≤2 := by exact_mod_cast hR
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hR' (neg_nonpos.mpr hz))
  have hDen : p^h*c^k*Real.exp (-z*2)≤growingDensityPinnedWindowNormalizerLower W κ q D R η := by
    unfold p growingDensityPinnedWindowNormalizerLower
    rw [mul_pow]
    calc
      _ = (((Real.exp (-11)/w^4)^h)*((Real.exp (-3*D)/3)^h))*(c^k*Real.exp (-z*2)) := by ring
      _ ≤ (((Real.exp (-11)/w^4)^h)*((Real.exp (-3*D)/3)^h))*
          ((growingDensityPinnedWindowFactorBase W q η)^((growingDensityPinnedWindowMarkedEdges κ R).card+1)*
            Real.exp (-z*((growingDensityPinnedWindowBoundaryRows R).card:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hM hB (Real.exp_nonneg _) ((pow_nonneg hc.le _).trans hM)) (by positivity)
      _ = _ := by change _ = ((Real.exp (-11)/w^4)^h*Real.exp (-z*((growingDensityPinnedWindowBoundaryRows R).card:ℝ)))*
          ((growingDensityPinnedWindowFactorBase W q η)^((growingDensityPinnedWindowMarkedEdges κ R).card+1)*
            (Real.exp (-3*D)/3)^h)
                  ring
  have hNum : (Real.exp (2*D)*(1+3*(W:ℝ)))^R.card≤V^h :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by unfold w; linarith) (Real.exp_nonneg _)) _
  have hRow : V/p=9*Real.exp (11+5*D)*w^5 := by
    have he : Real.exp (11+5*D)*Real.exp (-11)*Real.exp (-3*D)=Real.exp (2*D) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    unfold V p
    rw [← he]
    field_simp [hw.ne',Real.exp_ne_zero]
    ring
  have hInv : c⁻¹=8/δ := by unfold c; field_simp [hδ.ne']
  have hExp : Real.exp (growingDensityPinnedWindowComparisonExponent W q δ D R η) =
      (9*Real.exp (11+5*D)*w^5)^h*(8/δ)^k*Real.exp (z*2) := by
    have hW5 : Real.exp (5*Real.log w)=w^5 := by
      rw [show (5:ℝ)=((5:ℕ):ℝ) from rfl,Real.exp_nat_mul,Real.exp_log hw]
    have hZ : z*2=18*(2*(η:ℝ)+3)^2/(a:ℝ) := by unfold z; ring
    unfold growingDensityPinnedWindowComparisonExponent
    rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
    change (Real.exp (11+5*D+Real.log 9+5*Real.log w))^h*(8/δ)^k*
      Real.exp (18*(2*(η:ℝ)+3)^2/(a:ℝ))=_
    rw [← hZ,Real.exp_add _ (5*Real.log w),Real.exp_add _ (Real.log 9),hW5,Real.exp_log (by norm_num)]
    ring
  calc
    _ ≤ V^h/(p^h*c^k*Real.exp (-z*2)) :=
      div_le_div₀ (by unfold V; positivity) hNum (by positivity) hDen
    _ = _ := by
      rw [hExp,← hRow,← hInv,show -z*2=-(z*2) by ring,Real.exp_neg]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow,← inv_pow]
      ring

end NHBandPoisson
