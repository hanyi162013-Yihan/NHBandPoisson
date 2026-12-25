module

public import NHBandPoisson.PoissonDirectionSupport

/-! For every admissible refresh the restricted resolvent column belongs to
the same local subspace. Its coordinates solve the homogeneous system of
the resampled rows with the deterministic shift. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}


namespace DirectionRows

variable (R : DirectionRows i a p) (e : Site W n ↪ Site W L) (w : ℂ)

theorem noise_add_shift (Y : BandMatrix W L) (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) :
    R.noise e V Y + R.shift w V =
    directionScale W • (R.equations e (shiftedBandMatrix Y w) * V) := by
  have he : R.equations e (shiftedBandMatrix Y w) * V =
      R.equations e Y * V - w • V.submatrix R.center id := by
    ext j k
    simp only [Matrix.mul_apply,equations,Matrix.submatrix_apply,shiftedBandMatrix,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
      R.global_center,(directionRestrict e a).injective.eq_iff,id_eq]
    simp [mul_ite,ite_mul]
  rw [he,smul_sub,smul_smul,noise,shift,neg_smul,sub_eq_add_neg]

theorem refresh_equations (h : DirectionPlacement e a i.2) (X Y : BandMatrix W L) :
    R.equations e (shiftedBandMatrix (directionRefresh (e (a,i.2)).1 (X,Y)) w) =
      R.equations e (shiftedBandMatrix Y w) := by
  ext j k
  have he : (R.global e j.val).1 = (e (a,i.2)).1 :=
    (h _).mpr ⟨R.row j,congrArg e (R.site j)⟩
  simp [equations,shiftedBandMatrix,directionRefresh,he]

theorem refresh_span (h : DirectionPlacement e a i.2) (X Y : BandMatrix W L)
    (ht : (shiftedBandMatrix X w).det ≠ 0)
    (hu : (shiftedBandMatrix (directionRefresh (e (a,i.2)).1 (X,Y)) w).det ≠ 0) :
    let u := revisedCoreColumn (directionRefresh (e (a,i.2)).1 (X,Y)) w (e i)
    ∃ v, u ∘ directionRestrict e a = R.generator e (shiftedBandMatrix X w) *ᵥ v := by
  let D := directionRefresh (e (a,i.2)).1 (X,Y)
  apply R.generator_span e _ ht
  intro j hj
  have hn : j.1 ≠ (e (a,i.2)).1 := by
    intro he
    obtain ⟨k,hk⟩ := (h _).mp he
    obtain ⟨t,ht⟩ := R.cover k
    exact hj ⟨t,(congrArg e ht).trans hk.symm⟩
  have hi : j ≠ e i := fun he ↦ hj ⟨p,(R.pin_global e).trans he.symm⟩
  have hj' : shiftedBandMatrix X w j = shiftedBandMatrix D w j := by
    funext k
    simp [D,shiftedBandMatrix,directionRefresh,hn]
  have hu' := revisedCoreColumn_equations D w hu (e i) j
  simp only [Matrix.mulVec,hj']
  simpa only [Matrix.mulVec,hi,ite_false] using hu'

theorem refresh_kernel (h : DirectionPlacement e a i.2) (X Y : BandMatrix W L)
    (hD : DirectionReference e i a w (directionRefresh (e (a,i.2)).1 (X,Y)))
    (V : Matrix (RevisedCoreIndex W a) (Fin (m+1)) ℂ) (v : Fin (m+1) → ℂ)
    (hv : revisedCoreColumn (directionRefresh (e (a,i.2)).1 (X,Y)) w (e i) ∘
      directionRestrict e a = V *ᵥ v) :
    v ≠ 0 ∧ (R.noise e V Y + R.shift w V) *ᵥ v = 0 := by
  let D := directionRefresh (e (a,i.2)).1 (X,Y)
  obtain ⟨hs,ht,hne⟩ := hD
  constructor
  · intro hz
    rw [hz,Matrix.mulVec_zero] at hv
    exact hne (congrFun hv (directionCenter a i.2))
  · rw [R.noise_add_shift e w,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← hv,
      ← R.refresh_equations e w h X Y,R.equations_apply _ _ hs]
    have he : (fun j : RowOffPin p ↦
        (shiftedBandMatrix D w *ᵥ revisedCoreColumn D w (e i)) (R.global e j.val)) = 0 := by
      funext j
      have hn : R.global e j.val ≠ e i :=
        fun he ↦ j.property ((R.global e).injective (he.trans (R.pin_global e).symm))
      simp [revisedCoreColumn_equations D w ht,hn]
    exact (congrArg (fun u : RowOffPin p → ℂ ↦ directionScale W • u) he).trans (smul_zero _)

end DirectionRows

end NHBandPoisson

