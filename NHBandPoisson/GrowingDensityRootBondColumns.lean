module

public import NHBandPoisson.GrowingDensityRootNormalizedMoments

/-! An edge owned by its farther endpoint gives an outward bond column
with entries only in the two incident row blocks. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

private theorem mul_growingDensityRootAmplitude_left (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ)
    (s : Site W (n+1)) (e : Fin n) (he : e.castSucc<r) :
    (R*growingDensityRootAmplitudeBasis r a μ) s (e.castSucc,a)=
      ∑ b : Fin (n+1),if b.val≤e.val then R s (b,a)*(Real.sqrt (μ b):ℂ) else 0 := by
  have hlast : e.castSucc≠Fin.last n := by
    intro h
    exact e.isLt.ne (congrArg Fin.val h)
  have he₁ : ¬r<e.castSucc := not_lt_of_gt he
  have hCol (p : Site W (n+1)) :
      growingDensityRootAmplitudeBasis r a μ p (e.castSucc,a)=
        openPathAmplitudeBasis a μ p (e.castSucc,a) := by
    simp [growingDensityRootAmplitudeBasis,openPathAmplitudeBasis,he,he.ne,hlast,he₁]
  rw [Matrix.mul_apply]
  simp_rw [hCol,← Matrix.mul_apply]
  exact mul_openPathAmplitudeBasis_edge R a μ s e

private theorem mul_growingDensityRootAmplitude_right (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ)
    (s : Site W (n+1)) (e : Fin n) (he : r<e.succ) :
    (R*growingDensityRootAmplitudeBasis r a μ) s (e.succ,a)=
      ∑ b : Fin (n+1),if e.val<b.val then R s (b,a)*(Real.sqrt (μ b):ℂ) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have he₁ : ¬e.succ<r := not_lt_of_gt he
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [Finset.sum_eq_single a]
  · have h : e.succ≤b ↔ e.val<b.val := by
      change e.val+1≤b.val ↔ e.val<b.val
      omega
    by_cases hb : e.succ≤b
    · simp [growingDensityRootAmplitudeBasis,he,he.ne.symm,he₁,hb,h.mp hb]
    · simp [growingDensityRootAmplitudeBasis,he,he.ne.symm,he₁,hb,not_congr h |>.mp hb]
  · intro j _ hj
    simp [growingDensityRootAmplitudeBasis,he,he.ne.symm,he₁,hj]
  · simp

/-- In the rooted basis the left and right owned columns are the two
outward incidence columns, with opposite signs by the kernel equation. -/
theorem growingDensityRootNormalizedBond_apply (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ)
    (hR : R*ᵥalignedVector a μ=0) (hS : ∀ s j, ¬OpenAdjacent s.1 j.1 → R s j=0)
    (s : Site W (n+1)) (e : Fin n) :
    (R*growingDensityRootNormalizedBasis r a μ) s (r.succAbove e,a) =
      (if e.castSucc<r then 1 else -1)*
        (if s.1=e.succ then R s (e.castSucc,a)*(Real.sqrt (μ e.castSucc):ℂ)
          else if s.1=e.castSucc then -(R s (e.succ,a)*(Real.sqrt (μ e.succ):ℂ)) else 0)*
        (Real.sqrt (3*W):ℂ) := by
  have hAnchor : ((r.succAbove e,a):Site W (n+1))≠(r,a) :=
    fun h ↦ (Fin.succAbove_ne r e) (congrArg Prod.fst h)
  unfold growingDensityRootNormalizedBasis growingDensityRootStandardize
  rw [← Matrix.mul_assoc,Matrix.mul_diagonal,ite_eq_right hAnchor]
  by_cases he : e.castSucc<r
  · rw [Fin.succAbove_of_castSucc_lt r e he,mul_growingDensityRootAmplitude_left R r a μ s e he,
      alignedAmplitudePrefix_eq_incident R a μ hR hS,ite_eq_left he,one_mul]
  · have hr : r<e.succ := Fin.le_castSucc_iff.mp (le_of_not_gt he)
    rw [Fin.succAbove_of_lt_succ r e hr,mul_growingDensityRootAmplitude_right R r a μ s e hr]
    let f (b : Fin (n+1)) := R s (b,a)*(Real.sqrt (μ b):ℂ)
    have hTotal : (∑ b,if e.val<b.val then f b else 0)+(∑ b,if b.val≤e.val then f b else 0)=0 := by
      calc
        _ = ∑ b,f b := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : e.val<b.val
          · simp [hb,not_le_of_gt hb]
          · simp [hb,le_of_not_gt hb]
        _ = 0 := sum_alignedAmplitudeRow_eq_zero R a μ hR s
    rw [eq_neg_of_add_eq_zero_left hTotal,alignedAmplitudePrefix_eq_incident R a μ hR hS,
      ite_eq_right he,neg_one_mul]

theorem growingDensityRootNormalizedBond_off_incident (R : BandMatrix W (n+1))
    (r : Fin (n+1)) (a : Fin W) (μ : Fin (n+1)→ℝ)
    (hR : R*ᵥalignedVector a μ=0) (hS : ∀ s j, ¬OpenAdjacent s.1 j.1 → R s j=0)
    (s : Site W (n+1)) (e : Fin n) (hleft : s.1≠e.castSucc) (hright : s.1≠e.succ) :
    (R*growingDensityRootNormalizedBasis r a μ) s (r.succAbove e,a)=0 := by
  rw [growingDensityRootNormalizedBond_apply R r a μ hR hS]
  simp [hleft,hright]

end NHBandPoisson
