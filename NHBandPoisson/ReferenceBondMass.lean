module

public import NHBandPoisson.ReferenceBondLocal
public import NHBandPoisson.ActualPrefactorComparison
public import NHBandPoisson.DeletedBondAssignment

/-! Exact cancellation of the scale factors around the ring. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {W n : ℕ}

theorem prod_bondGeometricMass (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 ≤ μ j) :
    (∏ e, bondGeometricMass μ e) = ∏ j, μ j := by
  simp only [bondGeometricMass, Finset.prod_mul_distrib,
    Equiv.prod_comp (finRotate (n + 1)) (fun j ↦ Real.sqrt (μ j))]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ Real.mul_self_sqrt (hμ j)

theorem spectralMass_mul_prod_deleted_div_eq_cycleMass (x : Fin n → ℝ) (k e : Fin (n + 1)) :
    let μ := pinnedProfileMass x
    μ k * (∏ j, bondGeometricMass μ (e.succAbove j)) / (∏ j, μ j) =
      referenceCycleMassFactor (pinnedIncrementEquiv n x) k e := by
  let μ := pinnedProfileMass x
  let G := bondGeometricMass μ
  let D : ℝ := ∏ j : Fin n, G (e.succAbove j)
  have hg (d : Fin (n + 1)) : 0 < G d :=
    mul_pos (Real.sqrt_pos.2 (pinnedProfileMass_pos x _)) (Real.sqrt_pos.2 (pinnedProfileMass_pos x _))
  have hD : 0 < D := Finset.prod_pos fun j _ ↦ hg (e.succAbove j)
  have hprod : (∏ j, μ j) = G e * D :=
    (prod_bondGeometricMass μ (fun j ↦ (pinnedProfileMass_pos x j).le)).symm.trans (Fin.prod_univ_succAbove G e)
  change μ k * D / (∏ j, μ j) = _
  rw [hprod, mul_div_mul_right _ _ hD.ne']
  unfold referenceCycleMassFactor
  simp only [ringLogMassDiff_pinnedIncrementEquiv]
  change pinnedProfileMass x k /
    (Real.sqrt (pinnedProfileMass x e) * Real.sqrt (pinnedProfileMass x (finRotate (n + 1) e))) = _
  rw [sqrt_pinnedProfileMass, sqrt_pinnedProfileMass, pinnedProfileMass_eq_exp,
    ← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

/-- The set of outward slots assigned to a fixed block. -/
def assignedBondNeighbors (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Finset (Fin 3) :=
  Finset.univ.image (fun i : {j // block j = k} ↦ bondNeighborIndex k (e.succAbove (σ i.val)))

theorem own_slot_notMem_assignedBondNeighbors (block : Fin n → Fin (n + 1)) (e : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    1 ∉ assignedBondNeighbors block e σ k := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact bondNeighborIndex_ne_own k _ hi

/-- The coefficient attached to a feasible spectral row and deleted bond is
independent of the increments. -/
noncomputable def alignedReferenceTermCoefficient (a : Fin W) (c : AlignedMinorChoice a n)
    (r : Fin (n + 1)) (z : ℂ) : ℝ :=
  let b := amplitudeChoiceBlock a c
  alignedChoiceWeight a c z * (entryVariance W) ^ (n + 1) *
    alignedAmplitudeMultiplier c.1.val (b r) *
      ∏ k : Fin (n + 1), ((Fintype.card {i : Fin n // b (r.succAbove i) = k}).factorial : ℝ)

theorem alignedReferenceTermCoefficient_nonneg (a : Fin W) (c : AlignedMinorChoice a n)
    (r : Fin (n + 1)) (z : ℂ) : 0 ≤ alignedReferenceTermCoefficient a c r z := by
  unfold alignedReferenceTermCoefficient
  dsimp only
  have hweight := alignedChoiceWeight_nonneg a c z
  have hentry := entryVariance_nonneg W
  have hν := three_le_alignedAmplitudeMultiplier a c.1.property (amplitudeChoiceBlock a c r)
  positivity

/-- For a feasible term, divide by the pinned masses and identify the exact
mass-dependent reference expression. -/
theorem alignedReferenceTerm_eq_factor (hn : 3 ≤ n + 1) (a : Fin W) (c : AlignedMinorChoice a n)
    (r e : Fin (n + 1)) (z : ℂ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : DeletedBondMatching (amplitudeChoiceBlock a c ∘ r.succAbove) e σ) :
    let μ := pinnedProfileMass x
    let b := amplitudeChoiceBlock a c
    let block := b ∘ r.succAbove
    let A := normalizedAlignedBondMoment a μ c.1.val z
    alignedChoiceWeight a c z * amplitudeChoiceScale a c μ *
        alignedSpectralWeight a μ c.1.val (b r) *
        (determinantMoment (deleteEdgeMoments (A ∘ block) e)).re / (∏ j, μ j) =
      alignedReferenceTermCoefficient a c r z *
        referenceCycleTerm (pinnedIncrementEquiv n x) (b r) e (assignedBondNeighbors block e σ)
          (alignedAmplitudeMultiplier c.1.val) (‖z‖ ^ 2) := by
  let μ := pinnedProfileMass x
  let y := pinnedIncrementEquiv n x
  let b := amplitudeChoiceBlock a c
  let block := b ∘ r.succAbove
  let A := normalizedAlignedBondMoment a μ c.1.val z
  let S (j : Fin (n + 1)) := alignedRowMass a μ (j, a)
  let G := bondGeometricMass μ
  let β := alignedSpectralWeight a μ c.1.val (b r)
  let ν := alignedAmplitudeMultiplier c.1.val
  let w := alignedChoiceWeight a c z
  let τ := entryVariance W
  let I (j : Fin (n + 1)) := {i : Fin n // block i = j}
  let g (j : Fin (n + 1)) (i : I j) := e.succAbove (σ i.val)
  let F (j : Fin (n + 1)) := (((Fintype.card (I j)).factorial : ℕ) : ℝ)
  let D (j : Fin (n + 1)) := ((A j).submatrix (g j) (g j)).det.re
  let R (j : Fin (n + 1)) := referenceLocalMinor (y.val ((finRotate (n + 1)).symm j)) (y.val j)
    (ν j) (‖z‖ ^ 2) (assignedBondNeighbors block e σ j)
  have hμ := pinnedProfileMass_pos x
  have hD : (determinantMoment (deleteEdgeMoments (A ∘ block) e)).re = ∏ j, F j * D j :=
    determinantMoment_deletedBond_factor A (normalizedAlignedBondMoment_posSemidef hn a μ hμ c.1.property z)
      block e (normalizedAlignedBondMoment_support hn a μ c.1.val z) σ hσ
  have hscale : amplitudeChoiceScale a c μ = τ ^ (n + 1) * (S (b r) * ∏ i, S (block i)) := by
    unfold amplitudeChoiceScale alignedAmplitudeScale
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_succAbove (fun i ↦ alignedRowMass a μ (amplitudeChoiceBlock a c i, a)) r]
    rfl
  have hβ : S (b r) * β = ν (b r) * μ (b r) := by
    have hh := (alignedRowMass_pos a μ hμ (b r, a)).ne'
    change S (b r) * (ν (b r) * alignedRowShare a μ (b r, a) (b r)) = _
    rw [alignedRowShare_self]
    field_simp
    simp only [S]
    ring
  have hS : (∏ i, S (block i)) = ∏ j, S j ^ Fintype.card (I j) := by
    rw [← Fintype.prod_fiberwise block (fun i ↦ S (block i))]
    apply Finset.prod_congr rfl
    intro j _
    have h (i : I j) : S (block i.val) = S j := congrArg S i.property
    simp only [h, Finset.prod_const, Finset.card_univ]
    rfl
  have hlocal (j : Fin (n + 1)) :
      S j ^ Fintype.card (I j) * D j = (∏ i, G (g j i)) * R j := by
    apply alignedBondMinor_rowMass_mul_eq_referenceLocal hn a c.1.val z x j (g j)
    · exact e.succAbove_right_injective.comp (σ.injective.comp Subtype.val_injective)
    · intro i
      have h := hσ i.val
      change block i.val = g j i ∨ block i.val = finRotate (n + 1) (g j i) at h
      rw [i.property] at h
      exact (incident_iff_endpoint j (g j i)).mpr h
  have hG : (∏ j, ∏ i : I j, G (g j i)) = ∏ i, G (e.succAbove i) := by
    rw [Fintype.prod_fiberwise block (fun i ↦ G (e.succAbove (σ i))),
      Equiv.prod_comp σ (fun i ↦ G (e.succAbove i))]
  have hcombine : ((∏ i, S (block i)) * ∏ j, F j * D j) =
      (∏ j, F j) * (∏ i, G (e.succAbove i)) * ∏ j, R j := by
    rw [hS, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ j, F j * (S j ^ Fintype.card (I j) * D j) :=
        Finset.prod_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      _ = _ := by
        simp only [hlocal, Finset.prod_mul_distrib, hG, mul_assoc]
  change w * amplitudeChoiceScale a c μ * β * (determinantMoment (deleteEdgeMoments (A ∘ block) e)).re
        / (∏ j, μ j) =
      alignedReferenceTermCoefficient a c r z * referenceCycleTerm y (b r) e
        (assignedBondNeighbors block e σ) ν (‖z‖ ^ 2)
  rw [hD, hscale]
  calc
    _ = w * τ ^ (n + 1) * (S (b r) * β) * ((∏ i, S (block i)) * ∏ j, F j * D j) /
        (∏ j, μ j) := by ring
    _ = _ := by
      rw [hβ, hcombine]
      change _ = w * τ ^ (n + 1) * ν (b r) * (∏ j, F j) *
        (referenceCycleMassFactor y (b r) e * ∏ j, R j)
      rw [← spectralMass_mul_prod_deleted_div_eq_cycleMass x (b r) e]
      change _ = _ * (μ (b r) * (∏ i, G (e.succAbove i)) / (∏ j, μ j) * _)
      ring

end NHBandPoisson
