module

public import NHBandPoisson.OpenArbitraryCofactorMoments
public import NHBandPoisson.OpenRightReferenceSlopes
public import NHBandPoisson.RepeatedPathMoment
public import NHBandPoisson.BlockMeanSpread

/-! The amplitude row covariance depends only on the adjacent bond
shares. A distinguished row changes it by a single rank-one term. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

noncomputable def openCofactorBondShare (a : Fin W) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) (e : Fin n) : ℝ :=
  if PathIncident b e then μ (pathBondOutwardVertex b e) /
    openKernelNeighborMass (alignedVector a μ) b else 0

noncomputable def openCofactorBondMoment (a : Fin W) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) (τ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (openKernelNeighborMass (alignedVector a μ) b : ℂ) •
    bondLocalMoment (openCofactorBondShare a μ b) (fun e ↦ (pathBondLocalSign b e : ℂ)) τ

theorem sum_openCofactorBondShare_le_one (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0<μ b) (b : Fin (n+1)) :
    ∑ e, openCofactorBondShare a μ b e≤1 := by
  classical
  let s := Finset.univ.filter (fun e : Fin n ↦ PathIncident b e)
  let f := pathBondOutwardSlot b
  let P := openPathMaskedShare (pathLogMassIncrements μ) b
  have hInj : ∀ e ∈ s, ∀ e' ∈ s, f e=f e' → e=e' := by
    intro e he e' he' h
    exact pathBondOutwardSlot_injective_of_incident b e e' (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2 h
  unfold openCofactorBondShare
  rw [← Finset.sum_filter]
  change ∑ e ∈ s, μ (pathBondOutwardVertex b e) / openKernelNeighborMass (alignedVector a μ) b≤1
  have hEq : ∑ e ∈ s, μ (pathBondOutwardVertex b e) / openKernelNeighborMass (alignedVector a μ) b =
      ∑ j ∈ s.image f, P j := by
    rw [Finset.sum_image hInj]
    exact Finset.sum_congr rfl fun e he ↦
      (openPathMaskedShare_outward_eq a μ hμ b e (Finset.mem_filter.mp he).2).symm
  rw [hEq,← sum_openPathMaskedShare (pathLogMassIncrements μ) b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ maskedLocalShare_nonneg _ _ _ j)

theorem openCofactorBondMoment_posSemidef (a : Fin W) (μ : Fin (n+1) → ℝ)
    (hμ : ∀ b, 0<μ b) (b : Fin (n+1)) {τ : ℝ} (hτ : 0≤τ) :
    (openCofactorBondMoment a μ b τ).PosSemidef := by
  unfold openCofactorBondMoment
  have hS := (openKernelNeighborMass_aligned_pos a μ hμ b).le
  have hp (e : Fin n) : 0≤openCofactorBondShare a μ b e := by
    unfold openCofactorBondShare
    split
    · exact div_nonneg (hμ _).le hS
    · exact le_rfl
  exact (bondLocalMoment_posSemidef _ _ _ hp (norm_pathBondLocalSign_complex b) hτ
    (sum_openCofactorBondShare_le_one a μ hμ b)).smul (Complex.zero_le_real.mpr hS)

theorem openCofactorBondMoment_off_incidence (a : Fin W) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) (τ : ℝ) (e f : Fin n) (h : ¬PathIncident b e ∨ ¬PathIncident b f) :
    openCofactorBondMoment a μ b τ e f=0 := by
  unfold openCofactorBondMoment bondLocalMoment
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.diagonal_apply,
    Matrix.vecMulVec_apply]
  by_cases hef : e=f
  · subst f
    have h' := h.elim id id
    simp [openCofactorBondShare,h']
  · rcases h with h | h
    · simp [openCofactorBondShare,h,hef]
    · simp [openCofactorBondShare,h,hef]

noncomputable def openCofactorBondMean (a : Fin W) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) (e : Fin n) : ℂ :=
  (pathBondLocalSign b e : ℂ) * (openCofactorBondShare a μ b e : ℂ)

theorem openCofactorBondMoment_eq_centered_add (a : Fin W) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) (τ : ℝ) :
    openCofactorBondMoment a μ b τ =
      openCofactorBondMoment a μ b 0 +
        ((openKernelNeighborMass (alignedVector a μ) b*τ : ℝ):ℂ) •
          Matrix.vecMulVec (openCofactorBondMean a μ b) (star (openCofactorBondMean a μ b)) := by
  ext e f
  simp only [openCofactorBondMoment,bondLocalMoment,openCofactorBondMean,Matrix.add_apply,
    Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,smul_eq_mul,
    Complex.ofReal_zero,zero_sub,Complex.ofReal_neg,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

noncomputable def openCofactorRowTilt (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (b : Fin (n+1)) : ℝ :=
  3 * W * ‖z‖^2 * (μ b/openKernelNeighborMass (alignedVector a μ) b)

theorem openArbitraryNormalizedMoment_amplitude (hW : 0<W) (a : Fin W) (d r : Site W (n+1))
    (hr : r≠d) (z : ℂ) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (e f : Fin n) :
    openArbitraryNormalizedMoment a d z μ r (e.castSucc,a) (f.castSucc,a) =
      openCofactorBondMoment a μ r.1 (if r.2=a then openCofactorRowTilt a z μ r.1 else 0) e f := by
  let b := r.1
  let S := openKernelNeighborMass (alignedVector a μ) b
  let j := pathBondOutwardVertex b e
  let l := pathBondOutwardVertex b f
  let s := pathBondLocalSign b e
  let t := pathBondLocalSign b f
  have hS : 0<S := openKernelNeighborMass_aligned_pos a μ hμ b
  by_cases h : PathIncident b e ∧ PathIncident b f
  · have hj := pathBondOutwardVertex_adjacent b e h.1
    have hl := pathBondOutwardVertex_adjacent b f h.2
    have hEq : j=l ↔ e=f := ⟨pathBondOutwardVertex_injective_of_incident b e f h.1 h.2,
      congrArg (pathBondOutwardVertex b)⟩
    rw [openArbitraryNormalizedMoment_outward hW a d z μ (fun b ↦ (hμ b).le) r _ _ hr j l s t
      (openPathColumnSource_bond_of_incident a μ r e h.1)
      (openPathColumnSource_bond_of_incident a μ r f h.2)
      hj hl (pathBondOutwardVertex_ne b e) (pathBondOutwardVertex_ne b f) hS]
    have hP : openCofactorBondShare a μ b e=μ j/S := ite_eq_left h.1
    have hQ : openCofactorBondShare a μ b f=μ l/S := ite_eq_left h.2
    have hSc : (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hS.ne'
    change _ = openCofactorBondMoment a μ b _ e f
    have hDiag : (if e=f then (μ j:ℂ) else 0)=(s:ℂ)*(t:ℂ)*(if e=f then (μ j:ℂ) else 0) := by
      by_cases hEf : e=f
      · subst f
        have hs : (s:ℂ)*(s:ℂ)=1 := by
          rw [← Complex.ofReal_mul,← pow_two]
          exact_mod_cast pathBondLocalSign_sq b e
        simp only [ite_true]
        change (μ j:ℂ)=(s:ℂ)*(s:ℂ)*(μ j:ℂ)
        rw [hs,one_mul]
      · simp [hEf]
    unfold openCofactorBondMoment bondLocalMoment
    simp only [Matrix.smul_apply,Matrix.diagonal_apply,Matrix.add_apply,Matrix.vecMulVec_apply,
      Pi.star_apply,Complex.star_def,hP,hQ,smul_eq_mul,hEq,openCofactorRowTilt,Complex.real_smul]
    change _ = (S : ℂ) * ((if e=f then ((μ j/S:ℝ):ℂ) else 0)+_)
    have hed : (if e=f then ((μ j/S:ℝ):ℂ) else 0)=(if e=f then (μ j:ℂ) else 0)/(S:ℂ) := by
      split_ifs <;> simp
    rw [hed]
    conv_rhs => rw [hDiag]
    push_cast
    simp only [map_mul,map_div₀,Complex.conj_ofReal]
    change _ = (S:ℂ)*_
    rw [show (pathBondLocalSign b e:ℂ)=(s:ℂ) from rfl,show (pathBondLocalSign b f:ℂ)=(t:ℂ) from rfl]
    rw [show openKernelNeighborMass (alignedVector a μ) r.1=S from rfl]
    split_ifs <;> push_cast <;> field_simp [hSc] <;> ring
  · have hn := not_and_or.mp h
    rw [openCofactorBondMoment_off_incidence a μ b _ e f hn]
    apply openArbitraryNormalizedMoment_eq_zero_of_noSource a d z μ r _ _ hr
    rcases hn with h | h
    · exact Or.inl (by rw [openPathColumnSource_edge]; rw [ite_eq_right (fun he ↦ h (Or.inr he)),ite_eq_right (fun he ↦ h (Or.inl he))])
    · exact Or.inr (by rw [openPathColumnSource_edge]; rw [ite_eq_right (fun hf ↦ h (Or.inr hf)),ite_eq_right (fun hf ↦ h (Or.inl hf))])

end NHBandPoisson
