module

public import NHBandPoisson.GinibreFrameTangentGaussian
public import NHBandPoisson.GinibreFrameRankArray

/-! Orthogonal Hermitian components split into the leading block,
the last diagonal, and the real and imaginary last-column entries. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverOpenFrameLeadingComponent {k : ℕ} : K[k] → K[k+1]
  | .inl i => .inl i.castSucc
  | .inr (.inl p) => .inr (.inl (hermitianLeadingUpperEntry p))
  | .inr (.inr p) => .inr (.inr (hermitianLeadingUpperEntry p))

def crossoverOpenFrameShearComponent {k : ℕ} (p : Fin k × Fin 2) : K[k+1] :=
  if p.2 = 0 then .inr (.inl (hermitianLastUpperEntry p.1))
  else .inr (.inr (hermitianLastUpperEntry p.1))

def crossoverOpenFrameRankComponentEquiv (k : ℕ) :
    K[k] ⊕ (Fin 1 ⊕ (Fin k × Fin 2)) ≃ K[k+1] :=
  Equiv.ofBijective
    (Sum.elim crossoverOpenFrameLeadingComponent
      (Sum.elim (fun _ => .inl (Fin.last k)) crossoverOpenFrameShearComponent)) (by
    have hLead : Function.Injective (hermitianLeadingUpperEntry (n:=k)) := fun p r h =>
      Sum.inr_injective ((hermitianLastUpperEntrySplit k).injective
        (show hermitianLastUpperEntrySplit k (.inr p) =
          hermitianLastUpperEntrySplit k (.inr r) from h))
    have hLast : Function.Injective (hermitianLastUpperEntry (n:=k)) := fun p r h =>
      Sum.inl_injective ((hermitianLastUpperEntrySplit k).injective
        (show hermitianLastUpperEntrySplit k (.inl p) =
          hermitianLastUpperEntrySplit k (.inl r) from h))
    have hDisj (p : FlagLowerEntry k) (i : Fin k) :
        hermitianLeadingUpperEntry p ≠ hermitianLastUpperEntry i := by
      intro h
      have he : (Sum.inr p : Fin k ⊕ FlagLowerEntry k) = .inl i :=
        (hermitianLastUpperEntrySplit k).injective h
      cases he
    have hFin (i : Fin k) : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    constructor
    · intro p r h
      rcases p with (i|(p|p))|(_|⟨i,c⟩) <;>
        rcases r with (j|(r|r))|(j|⟨j,d⟩)
      all_goals try fin_cases c
      all_goals try fin_cases d
      all_goals simp only [Sum.elim_inl, Sum.elim_inr,
        crossoverOpenFrameLeadingComponent,crossoverOpenFrameShearComponent] at h
      all_goals simp_all [Fin.castSucc_ne_last,hLead.eq_iff,hLast.eq_iff,
        Ne.symm (hDisj _ _)]
      all_goals exact Subsingleton.elim _ _
    · rintro (i|(p|p))
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
        · exact ⟨.inl (.inl j),rfl⟩
        · exact ⟨.inr (.inl 0),rfl⟩
      · obtain ⟨j,hj⟩ := (hermitianLastUpperEntrySplit k).surjective p
        rcases j with j|j
        · exact ⟨.inr (.inr (j,0)),congrArg (fun r => Sum.inr (Sum.inl r)) hj⟩
        · exact ⟨.inl (.inr (.inl j)),congrArg (fun r => Sum.inr (Sum.inl r)) hj⟩
      · obtain ⟨j,hj⟩ := (hermitianLastUpperEntrySplit k).surjective p
        rcases j with j|j
        · exact ⟨.inr (.inr (j,1)),congrArg (fun r => Sum.inr (Sum.inr r)) hj⟩
        · exact ⟨.inl (.inr (.inr j)),congrArg (fun r => Sum.inr (Sum.inr r)) hj⟩)

theorem hermitianLastCoordinateSplitEquiv_tangentOfComponents {k : ℕ}
    (x : K[k+1] → ℝ) :
    hermitianLastCoordinateSplitEquiv k (ginibreHermitianTangentOfComponents x) =
      (x (.inl (Fin.last k)),
        ((fun j => ⟨x (crossoverOpenFrameShearComponent (j,0)) / Real.sqrt 2,
          x (crossoverOpenFrameShearComponent (j,1)) / Real.sqrt 2⟩),
         ginibreHermitianTangentOfComponents (x ∘ crossoverOpenFrameLeadingComponent))) := by
  rw [hermitianLastCoordinateSplitEquiv_apply]
  rfl

theorem measurable_crossoverOpenFrameTangentOfComponents {J : Type*} [Fintype J] {k : ℕ} :
    Measurable (fun x : K[k] → EuclideanSpace ℝ J => fun i : J =>
      ginibreHermitianTangentOfComponents (fun p => x p i)) := by
  apply measurable_pi_iff.mpr
  intro i
  have h (p : K[k]) : Measurable (fun x : K[k] → EuclideanSpace ℝ J => x p i) :=
    (PiLp.continuous_apply 2 (fun _ : J => ℝ) i).measurable.comp (measurable_pi_apply p)
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr fun j => h (.inl j)
  · apply measurable_pi_iff.mpr
    intro p
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.measurable.comp ((h (.inr (.inl p))).div_const _)).add
      ((Complex.continuous_ofReal.measurable.comp ((h (.inr (.inr p))).div_const _)).mul_const _)

end NHBandPoisson
