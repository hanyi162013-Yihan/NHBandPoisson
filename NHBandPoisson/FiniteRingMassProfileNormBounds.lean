module

public import NHBandPoisson.RingBlockMassMaximumLimit

/-! Finite normalized profiles have a deterministic length bound
and an exponential bound in the scaled log-path norm. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem norm_ringScaledBlockMassReadout_eq_siteMaximum (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k+1)) :
    ‖ringScaledBlockMassReadout (k+1) W y‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (k+1) ↦
        ((k+1:ℕ):ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j) := by
  let ℓ := k+1
  let c := Real.sqrt (W/(ℓ:ℝ))
  let a := Real.sqrt ((ℓ:ℝ)/W)
  let X := ringIncrementPathReadout ℓ c y
  let m := ringPathSiteMean ℓ (exponentialPath a X)
  let g (s : ℝ) := m⁻¹*Real.exp (a*s)
  let f := ringScaledBlockMassReadout ℓ W y
  let F (j : Fin ℓ) := f (quadraticRingSiteTime j)
  have hm : 0 < m := ringPathSiteMean_exponentialPath_pos (Nat.succ_pos k) a X
  have hg : Monotone g := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))
      (inv_nonneg.mpr hm.le)
  have hf (t : unitInterval) : f t = g (X t) := rfl
  have hf₀ (t : unitInterval) : 0 ≤ f t := by
    rw [hf]
    exact mul_nonneg (inv_nonneg.mpr hm.le) (Real.exp_nonneg _)
  have hSite (j : Fin ℓ) : F j = (ℓ:ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j :=
    ringScaledBlockMassReadout_at_site k hW y j
  let E := Finset.univ.sup' Finset.univ_nonempty F
  have hFe (j : Fin ℓ) : F j ≤ E := Finset.le_sup' F (Finset.mem_univ j)
  have hE : 0 ≤ E := (hf₀ (quadraticRingSiteTime (0:Fin ℓ))).trans (hFe 0)
  change ‖f‖ = Finset.univ.sup' Finset.univ_nonempty
    (fun j : Fin ℓ ↦ (ℓ:ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j)
  rw [show (fun j : Fin ℓ ↦ (ℓ:ℝ)*normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y) j) = F
    from funext fun j ↦ (hSite j).symm]
  change ‖f‖ = E
  refine le_antisymm ((ContinuousMap.norm_le _ hE).mpr ?_) ?_
  · intro t
    rw [Real.norm_of_nonneg (hf₀ t),hf]
    obtain ⟨j,l,θ,hθ,hθ',hCell⟩ := exists_ringIncrementPathReadout_cell (Nat.succ_pos k) c y t
    let u := X (quadraticRingSiteTime j)
    let v := X (quadraticRingSiteTime l)
    have hhi : X t ≤ max u v := by
      change X t = (1-θ)*u+θ*v at hCell
      rw [hCell]
      calc
        _ ≤ (1-θ)*max u v+θ*max u v :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ'))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ)
        _ = _ := by ring
    refine (hg hhi).trans ?_
    rcases le_total u v with h | h
    · rw [max_eq_right h,← hf]
      exact hFe l
    · rw [max_eq_left h,← hf]
      exact hFe j
  · apply Finset.sup'_le
    intro j _
    change f (quadraticRingSiteTime j) ≤ ‖f‖
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (quadraticRingSiteTime j))

theorem norm_ringScaledBlockMassReadout_le_length (k : ℕ) {W : ℝ} (hW : 0 < W)
    (y : RingIncrements (k+1)) :
    ‖ringScaledBlockMassReadout (k+1) W y‖ ≤ 2*((k+1:ℕ):ℝ) := by
  let g := ringScaledBlockMassReadout (k+1) W y
  let M : ℝ := (k+1:ℕ)
  let p := normalizedProfileBlockMass ((pinnedIncrementEquiv k).symm y)
  have hM : 1 ≤ M := by
    change (1:ℝ) ≤ ((k+1:ℕ):ℝ)
    exact_mod_cast Nat.succ_pos k
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hp (j : Fin (k+1)) : 0 ≤ p j :=
    normalizedProfileBlockMass_nonneg _ _
  have hpSum : ∑ j, p j = 1 := sum_normalizedProfileBlockMass _
  have hp₁ (j : Fin (k+1)) : p j ≤ 1 := hpSum ▸
    Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_univ j)
  have hDev : ringBlockMassMaximumDeviation k y ≤ M := by
    apply (ringBlockMassMaximumDeviation_le_iff k y M).mpr
    intro j
    change |M*p j-1| ≤ M
    have hpL := mul_nonneg hM₀ (hp j)
    have hpU := mul_le_of_le_one_right hM₀ (hp₁ j)
    exact abs_le.mpr ⟨by linarith only [hM,hpL],by linarith only [hpU]⟩
  change ‖g‖ ≤ 2*M
  calc
    _ = ‖(g-1)+1‖ := by rw [sub_add_cancel]
    _ ≤ ‖g-1‖+‖(1:C(unitInterval,ℝ))‖ := norm_add_le _ _
    _ ≤ M+1 := by rw [norm_ringScaledBlockMassReadout_sub_one_eq k hW,norm_one]; exact add_le_add hDev le_rfl
    _ ≤ _ := by linarith only [hM]

theorem norm_ringScaledBlockMassPath_le_exp {ℓ : ℕ} (hℓ : 0 < ℓ) {s : ℝ} (hs : 0 ≤ s)
    (f : C(unitInterval, ℝ)) :
    ‖ringScaledBlockMassPath ℓ s f‖ ≤ Real.exp (2*s*‖f‖) := by
  let b := s*‖f‖
  let E := exponentialPath s f
  let m := ringPathSiteMean ℓ E
  have hm : 0 < m := ringPathSiteMean_exponentialPath_pos hℓ s f
  have hb (t : unitInterval) : |s*f t| ≤ b := by
    rw [abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t) hs
  have hLB (t : unitInterval) : Real.exp (-b) ≤ E t := by
    rw [show E t = Real.exp (s*f t) from rfl,Real.exp_le_exp]
    exact neg_le_of_abs_le (hb t)
  have hmLB : Real.exp (-b) ≤ m := by
    rw [show m = ringPathSiteMean ℓ E from rfl,ringPathSiteMean_apply]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hℓ)).mpr
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin ℓ))) fun j _ ↦ hLB (quadraticRingSiteTime j))
  have hInv : m⁻¹ ≤ Real.exp b := by
    simpa only [← Real.exp_neg,neg_neg] using inv_anti₀ (Real.exp_pos (-b)) hmLB
  apply (ContinuousMap.norm_le _ (Real.exp_nonneg _)).mpr
  intro t
  change ‖m⁻¹*Real.exp (s*f t)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hE : Real.exp (s*f t) ≤ Real.exp b :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hb t))
  refine (mul_le_mul hInv hE (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  dsimp [b]
  ring

end NHBandPoisson
