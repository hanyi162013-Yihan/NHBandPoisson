module

public import NHBandPoisson.AlignedNumeratorPolynomial
public import NHBandPoisson.OpenProfileDirectionalCurvature
public import NHBandPoisson.SymmetricSecondDerivative

/-! The directional second derivative of the negative log-profile density
is bounded by the edge energy on either geometry. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

private theorem contDiff_pinnedProfile_affine (x h : Fin n → ℝ) (i : Fin (n+1)) :
    ContDiff ℝ 2 (fun t : ℝ ↦ pinnedRealProfile (x+t • h) i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [pinnedRealProfile,Fin.cons_zero] using (contDiff_const (c := (0:ℝ)))
  · change ContDiff ℝ 2 (fun t : ℝ ↦ x j+t*h j)
    fun_prop

private theorem contDiff_mass_affine (x h : Fin n → ℝ) (i : Fin (n+1)) :
    ContDiff ℝ 2 (fun t : ℝ ↦ pinnedProfileMass (x+t • h) i) := by
  simp only [pinnedProfileMass_eq_exp]
  exact Real.contDiff_exp.comp (contDiff_pinnedProfile_affine x h i)

private theorem contDiff_ratioEnergy_comp (q : ℝ) (D : ℝ → ℝ)
    (hD : ContDiff ℝ 2 D) (hD₀ : ∀ t,0<D t) :
    ContDiff ℝ 2 (fun t ↦ ratioEnergy q (D t)) := by
  have hlog := (hD.div_const 3).log (fun t ↦ div_ne_zero (hD₀ t).ne' (by norm_num))
  have hInv : ContDiff ℝ 2 (fun t ↦ 3/D t) :=
    contDiff_const.div hD (fun t ↦ (hD₀ t).ne')
  exact hlog.add (contDiff_const.mul (hInv.sub contDiff_const))

private theorem contDiff_periodicEnergy_affine (q : ℝ) (x h : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ periodicEnergy q (pinnedIncrementEquiv n (x+t • h)).val) := by
  let y (t : ℝ) := (pinnedIncrementEquiv n (x+t • h)).val
  have hy (i : Fin (n+1)) : ContDiff ℝ 2 (fun t ↦ y t i) := by
    simp only [y,pinnedIncrementEquiv_val,logMassIncrements]
    exact (contDiff_pinnedProfile_affine x h (finRotate (n+1) i)).sub (contDiff_pinnedProfile_affine x h i)
  change ContDiff ℝ 2 (fun t ↦ ∑ i, ratioEnergy q
    (neighborhoodRatio (y t ((finRotate (n+1)).symm i)) (y t i)))
  apply ContDiff.sum
  intro i _
  apply contDiff_ratioEnergy_comp
  · unfold neighborhoodRatio
    exact (contDiff_const.add (Real.contDiff_exp.comp (hy ((finRotate (n+1)).symm i)).neg)).add
      (Real.contDiff_exp.comp (hy i))
  · exact fun t ↦ neighborhoodRatio_pos _ _

private theorem contDiff_openPathPotential_affine (q : Fin (n+1) → ℝ) (x h : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ openPathPotential q (pathLogMassIncrements (pinnedProfileMass (x+t • h)))) := by
  let y (t : ℝ) := pathLogMassIncrements (pinnedProfileMass (x+t • h))
  have hy (i : Fin n) : ContDiff ℝ 2 (fun t ↦ y t i) := by
    simp only [y,pathLogMassIncrements,pinnedProfileMass_eq_exp,Real.log_exp]
    exact (contDiff_pinnedProfile_affine x h i.succ).sub (contDiff_pinnedProfile_affine x h i.castSucc)
  change ContDiff ℝ 2 (fun t ↦ ∑ i, ratioEnergy (q i) (openPathVertexRatio (y t) i))
  apply ContDiff.sum
  intro i _
  apply contDiff_ratioEnergy_comp
  · have hL : ContDiff ℝ 2 (fun t ↦ openPathVertexLeft (y t) i) := by
      unfold openPathVertexLeft
      apply ContDiff.sum
      intro e _
      by_cases he : e.succ=i
      · simp only [he,ite_true]
        exact Real.contDiff_exp.comp (hy e).neg
      · simpa only [he,ite_false] using (contDiff_const (c := (0:ℝ)))
    have hR : ContDiff ℝ 2 (fun t ↦ openPathVertexRight (y t) i) := by
      unfold openPathVertexRight
      apply ContDiff.sum
      intro e _
      by_cases he : e.castSucc=i
      · simp only [he,ite_true]
        exact Real.contDiff_exp.comp (hy e)
      · simpa only [he,ite_false] using (contDiff_const (c := (0:ℝ)))
    exact (contDiff_const.add hL).add hR
  · exact fun t ↦ openPathVertexRatio_pos (y t) i

theorem contDiff_alignedProfilePotential_affine (hn : 3≤n+1) (a : Fin W) (z : ℂ)
    (hz : ‖z‖≤1) (x h : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ alignedProfilePotential a z (x+t • h)) := by
  let f (t : ℝ) := x+t • h
  have hM : ContDiff ℝ 2 (fun t ↦ ∑ j, pinnedRealProfile (f t) j) :=
    ContDiff.sum fun j _ ↦ contDiff_pinnedProfile_affine x h j
  have hP : ContDiff ℝ 2 (fun t ↦ Real.log (alignedMinorMassNumerator a z (f t))) :=
    (((alignedMinorMassNumerator_hasPolynomial (n := n) a z hz).comp f).contDiff
      (contDiff_mass_affine x h)).log (fun t ↦ (alignedMinorMassNumerator_pos hn a z hz (f t)).ne')
  simp_rw [alignedProfilePotential_eq hn a z hz,sum_log_alignedRowMass_eq hn]
  have hV : ContDiff ℝ 2 (fun t ↦ (W:ℝ)*periodicEnergy (‖z‖^2) (pinnedIncrementEquiv n (f t)).val) :=
    contDiff_const.mul (contDiff_periodicEnergy_affine (‖z‖^2) x h)
  have hG : ContDiff ℝ 2 (fun t ↦ (5*(W:ℝ))*((∑ j,pinnedRealProfile (f t) j)+
      periodicEnergy 0 (pinnedIncrementEquiv n (f t)).val + (n+1:ℝ)*Real.log 3)) :=
    contDiff_const.mul ((hM.add (contDiff_periodicEnergy_affine 0 x h)).add contDiff_const)
  exact (((hV.add hM).add hG).sub hP)

theorem contDiff_openProfilePotential_affine (k : ℕ) (z : ℂ) (hz : ‖z‖≤1) (x h : Fin n → ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ openProfilePotential k z (x+t • h)) := by
  let f (t : ℝ) := x+t • h
  have hM : ContDiff ℝ 2 (fun t ↦ ∑ j, pinnedRealProfile (f t) j) :=
    ContDiff.sum fun j _ ↦ contDiff_pinnedProfile_affine x h j
  have hP : ContDiff ℝ 2 (fun t ↦ Real.log (openAlignedMassNumerator (0 : Fin (k+1)) z (f t))) :=
    (((openAlignedMassNumerator_hasPolynomial (n := n) (0 : Fin (k+1)) z hz).comp f).contDiff
      (contDiff_mass_affine x h)).log (fun t ↦ (openAlignedMassNumerator_pos k z hz (f t)).ne')
  simp_rw [openProfilePotential_eq k z hz,sum_log_openAlignedMass]
  have hV : ContDiff ℝ 2 (fun t ↦ ((k+1:ℕ):ℝ)*openPathPotential (fun _ ↦ ‖z‖^2)
      (pathLogMassIncrements (pinnedProfileMass (f t)))) :=
    contDiff_const.mul (contDiff_openPathPotential_affine (fun _ ↦ ‖z‖^2) x h)
  have hG : ContDiff ℝ 2 (fun t ↦ (5*((k+1:ℕ):ℝ))*((∑ j,pinnedRealProfile (f t) j)+
      openPathPotential (fun _ ↦ 0) (pathLogMassIncrements (pinnedProfileMass (f t))) +
        ((n+1:ℕ):ℝ)*Real.log 3)) :=
    contDiff_const.mul ((hM.add (contDiff_openPathPotential_affine (fun _ ↦ 0) x h)).add contDiff_const)
  exact (((hV.add hM).add hG).sub hP)

theorem iteratedDeriv_alignedProfilePotential_le (hn : 3≤n+1) (a : Fin W)
    (z : ℂ) (hz : ‖z‖≤1) (x : Fin n → ℝ) (h : Fin (n+1) → ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ alignedProfilePotential a z (x+t • pinnedProfileDirection h)) 0 ≤
      (84*(W:ℝ))*∑ j, (h (finRotate (n+1) j)-h j)^2 := by
  let d := pinnedProfileDirection h
  apply iteratedDeriv_two_le_of_symmetric_upper (contDiff_alignedProfilePotential_affine hn a z hz x d)
  intro t
  have hE (e : Fin (n+1)) : (pinnedIncrementEquiv n (t • d)).val e =
      t*(h (finRotate (n+1) e)-h e) := by
    rw [map_smul]
    change t*(pinnedIncrementEquiv n d).val e=_
    rw [pinnedIncrementEquiv_direction_val]
  have hB := alignedProfilePotential_symmetric_upper hn a z hz x (t • d)
  simp only [hE,mul_pow,← Finset.mul_sum,← mul_assoc] at hB
  rw [neg_smul,← sub_eq_add_neg,zero_smul,add_zero]
  exact hB.trans_eq (by ring)

theorem iteratedDeriv_openProfilePotential_le (k : ℕ) (z : ℂ) (hz : ‖z‖≤1)
    (x : Fin n → ℝ) (h : Fin (n+1) → ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ openProfilePotential k z (x+t • pinnedProfileDirection h)) 0 ≤
      (84*((k+1:ℕ):ℝ))*∑ e : Fin n, (h e.succ-h e.castSucc)^2 := by
  let d := pinnedProfileDirection h
  apply iteratedDeriv_two_le_of_symmetric_upper (contDiff_openProfilePotential_affine k z hz x d)
  intro t
  have hFull (i : Fin (n+1)) : pinnedRealProfile (t • d) i=t*(h i-h 0) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [pinnedRealProfile]
    · rfl
  have hE (e : Fin n) :
      pinnedRealProfile (t • d) e.succ-pinnedRealProfile (t • d) e.castSucc=
        t*(h e.succ-h e.castSucc) := by
    rw [hFull,hFull]
    ring
  have hB := openProfilePotential_symmetric_upper k z hz x (t • d)
  simp only [hE,mul_pow,← Finset.mul_sum,← mul_assoc] at hB
  rw [neg_smul,← sub_eq_add_neg,zero_smul,add_zero]
  exact hB.trans_eq (by ring)

end NHBandPoisson
