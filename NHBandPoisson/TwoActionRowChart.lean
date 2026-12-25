module

public import NHBandPoisson.GaussianRegression
public import NHBandPoisson.SupportedEigenlineTranslation

/-! A two-pivot Gaussian row chart for two prescribed eigenlines. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {J : Type*}

noncomputable def twoRowPivotDet (a b : J → ℂ) (p q : J) : ℂ :=
  a p*b q-a q*b p

theorem exists_twoRowPivotDet_ne_zero (a b : J → ℂ) (p : J) (ha : a p≠0)
    (h : ¬ ∃ c : ℂ, ∀ j, b j=c*a j) :
    ∃ q, twoRowPivotDet a b p q≠0 := by
  by_contra! hzero
  apply h
  refine ⟨b p/a p,fun j ↦ ?_⟩
  have hProd := sub_eq_zero.mp (hzero j)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ha).2
  rw [mul_comm (b j) (a p),mul_comm (b p) (a j)]
  exact hProd

theorem twoRowPivotDet_ne_zero_imp_ne {a b : J → ℂ} {p q : J}
    (h : twoRowPivotDet a b p q≠0) : p≠q := by
  rintro rfl
  exact h (sub_self _)

theorem exists_block_twoRowPivotDet_ne_zero
    {W ℓ : ℕ} (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (hR : ∀ b, R b b)
    (A : BandMatrix W ℓ) (hA : ∀ i j, ¬R i.1 j.1 → A i j=0)
    (v w : BandVector W ℓ) (z t : ℂ) (hzt : z≠t) (hv : A *ᵥ v=z • v) (hw : A *ᵥ w=t • w)
    (i : Site W ℓ) (hvi : v i≠0) (hwi : w i≠0) :
    ∃ q : AllowedBlockSites W R i.1, twoRowPivotDet
      (fun j : AllowedBlockSites W R i.1 ↦ v j.val) (fun j ↦ w j.val) ⟨i,hR _⟩ q≠0 :=
  exists_twoRowPivotDet_ne_zero _ _ ⟨i,hR _⟩ hvi
    (differentEigenvalues_no_proportional_blockRestrictions R hR A hA v w z t hzt hv hw i hwi)

theorem continuous_twoRowPivotDet (p q : J) :
    Continuous (fun a : (J → ℂ) × (J → ℂ) ↦ twoRowPivotDet a.1 a.2 p q) := by
  unfold twoRowPivotDet
  fun_prop

variable [Fintype J] [DecidableEq J]

noncomputable def rowAtTwoActions (a b : J → ℂ) (p q : J)
    (u v : ℂ) (x : J → ℂ) : J → ℂ :=
  let s := u-gaussianRowAction a x
  let t := v-gaussianRowAction b x
  let d := twoRowPivotDet a b p q
  x + Pi.single p ((s*b q-t*a q)/d) + Pi.single q ((a p*t-b p*s)/d)

theorem gaussianRowAction_piSingle (a : J → ℂ) (p : J) (c : ℂ) :
    gaussianRowAction a (Pi.single p c)=a p*c := by
  unfold gaussianRowAction
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

theorem gaussianRowAction_rowAtTwoActions (a b : J → ℂ) (p q : J)
    (h : twoRowPivotDet a b p q≠0) (u v : ℂ) (x : J → ℂ) :
    gaussianRowAction a (rowAtTwoActions a b p q u v x)=u ∧
      gaussianRowAction b (rowAtTwoActions a b p q u v x)=v := by
  simp only [rowAtTwoActions,gaussianRowAction_add,gaussianRowAction_piSingle]
  constructor
  · field_simp [h]
    unfold twoRowPivotDet
    ring
  · field_simp [h]
    unfold twoRowPivotDet
    ring

theorem rowAtTwoActions_eq_apply_of_ne (a b : J → ℂ) {p q : J}
    (u v : ℂ) (x : J → ℂ) {j : J} (hp : j≠p) (hq : j≠q) :
    rowAtTwoActions a b p q u v x j=x j := by
  simp only [rowAtTwoActions,Pi.add_apply,Pi.single_eq_of_ne hp,Pi.single_eq_of_ne hq,add_zero]

theorem rowAtTwoActions_eq_self_of_actions (a b : J → ℂ) (p q : J) (x : J → ℂ) :
    rowAtTwoActions a b p q (gaussianRowAction a x) (gaussianRowAction b x) x=x := by
  simp [rowAtTwoActions]

theorem row_eq_of_twoActions_and_offPivot (a b : J → ℂ) {p q : J}
    (h : twoRowPivotDet a b p q≠0) {x y : J → ℂ}
    (ha : gaussianRowAction a x=gaussianRowAction a y)
    (hb : gaussianRowAction b x=gaussianRowAction b y)
    (hOff : ∀ j, j≠p → j≠q → x j=y j) :
    x=y := by
  have hpq := twoRowPivotDet_ne_zero_imp_ne h
  let d := x-y
  have hDecomp : x=y+Pi.single p (d p)+Pi.single q (d q) := by
    funext j
    by_cases hp : j=p
    · subst j
      simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hpq,d,Pi.sub_apply,add_zero]
      ring
    by_cases hq : j=q
    · subst j
      simp only [Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hpq.symm,d,Pi.sub_apply,add_zero]
      ring
    · simp only [Pi.add_apply,Pi.single_eq_of_ne hp,Pi.single_eq_of_ne hq,add_zero,hOff j hp hq]
  have hAction (c : J → ℂ) (hc : gaussianRowAction c x=gaussianRowAction c y) :
      c p*d p+c q*d q=0 := by
    rw [hDecomp,gaussianRowAction_add,gaussianRowAction_add,gaussianRowAction_piSingle,
      gaussianRowAction_piSingle] at hc
    exact (add_left_cancel (show gaussianRowAction c y+(c p*d p+c q*d q)=
      gaussianRowAction c y+0 by simpa only [← add_assoc,add_zero] using hc))
  have hP : d p=0 := (mul_eq_zero.mp (show twoRowPivotDet a b p q*d p=0 by
    unfold twoRowPivotDet
    linear_combination b q*hAction a ha - a q*hAction b hb)).resolve_left h
  have hQ : d q=0 := (mul_eq_zero.mp (show twoRowPivotDet a b p q*d q=0 by
    unfold twoRowPivotDet
    linear_combination a p*hAction b hb - b p*hAction a ha)).resolve_left h
  simpa [hP,hQ] using hDecomp

theorem rowAtTwoActions_eq_of_constraint (a b : J → ℂ) {p q : J}
    (h : twoRowPivotDet a b p q≠0) (u v : ℂ) {x y : J → ℂ}
    (hu : gaussianRowAction a y=u) (hv : gaussianRowAction b y=v)
    (hOff : ∀ j, j≠p → j≠q → x j=y j) :
    rowAtTwoActions a b p q u v x=y := by
  obtain ⟨ha,hb⟩ := gaussianRowAction_rowAtTwoActions a b p q h u v x
  exact row_eq_of_twoActions_and_offPivot a b h (ha.trans hu.symm) (hb.trans hv.symm)
    (fun j hp hq ↦ (rowAtTwoActions_eq_apply_of_ne a b u v x hp hq).trans (hOff j hp hq))

theorem continuous_rowAtTwoActions (a b : J → ℂ) (p q : J) :
    Continuous (fun s : (ℂ × ℂ) × (J → ℂ) ↦ rowAtTwoActions a b p q s.1.1 s.1.2 s.2) := by
  let Y := (ℂ × ℂ) × (J → ℂ)
  let U (y : Y) := y.1.1-gaussianRowAction a y.2
  let V (y : Y) := y.1.2-gaussianRowAction b y.2
  have hU : Continuous U := continuous_fst.fst.sub ((continuous_gaussianRowAction a).comp continuous_snd)
  have hV : Continuous V := continuous_fst.snd.sub ((continuous_gaussianRowAction b).comp continuous_snd)
  have hSingle (k : J) : Continuous (fun z : ℂ ↦ (Pi.single k z : J → ℂ)) := by
    apply continuous_pi
    intro j
    by_cases h : j=k
    · subst j
      simp only [Pi.single_eq_same]
      fun_prop
    · simpa only [Pi.single_eq_of_ne h] using (continuous_const : Continuous (fun _ : ℂ ↦ (0:ℂ)))
  have hF := (((hU.mul_const (b q)).sub (hV.mul_const (a q))).div_const
    (twoRowPivotDet a b p q))
  have hG := (((hV.const_mul (a p)).sub (hU.const_mul (b p))).div_const
    (twoRowPivotDet a b p q))
  exact (continuous_snd.add ((hSingle p).comp hF)).add ((hSingle q).comp hG)

end NHBandPoisson
