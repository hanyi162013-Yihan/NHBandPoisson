module

public import NHBandPoisson.CrossoverRetainedWickBlocks
public import NHBandPoisson.CrossoverWickSiteVariance

/-! A finite family of labeled cyclic innovations can be read from
consecutive scalar Gaussian blocks, with all labels of each site contiguous. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable (I : Type*) [Fintype I]

def crossoverInnovationChannelIndex (L : ℕ) : Fin L × I ≃ Fin (L * Fintype.card I) :=
  (Equiv.prodCongr (.refl (Fin L)) (Fintype.equivFin I)).trans finProdFinEquiv

theorem crossoverInnovationChannelIndex_val {L : ℕ} (i : Fin L) (a : I) :
    (crossoverInnovationChannelIndex I L (i,a)).val = i.val * Fintype.card I + (Fintype.equivFin I a).val := by
  change (Fintype.equivFin I a).val + Fintype.card I * i.val = _
  ac_rfl

theorem crossoverInnovationChannel_reindex {L : ℕ} (x : Fin (L * Fintype.card I) → ℝ) (i : Fin L × I) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin L × I ↦ ℝ) (crossoverInnovationChannelIndex I L).symm x i =
      x (crossoverInnovationChannelIndex I L i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (crossoverInnovationChannelIndex I L).symm
    (β := fun _ ↦ ℝ) x (crossoverInnovationChannelIndex I L i)
  simpa only [Equiv.symm_apply_apply] using h

def crossoverFiniteChannelInnovations (L : ℕ) (x : ℕ → ℝ) (i : Fin L × I) : ℝ :=
  crossoverFiniteInnovations (L * Fintype.card I) x (crossoverInnovationChannelIndex I L i)

def crossoverGaussianChannelBlock (d : ℕ) (x : ℕ → ℝ) (j : ℕ) (i : Fin d × I) : ℝ :=
  crossoverGaussianBlock (d * Fintype.card I) x j (crossoverInnovationChannelIndex I d i)

theorem measurePreserving_crossoverFiniteChannelInnovations (L : ℕ) :
    MeasurePreserving (crossoverFiniteChannelInnovations I L) crossoverInfiniteInnovationLaw
      (Measure.pi (fun _ : Fin L × I ↦ gaussianReal 0 1)) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin L × I ↦ gaussianReal 0 1) (crossoverInnovationChannelIndex I L).symm).comp
    (measurePreserving_crossoverFiniteInnovations (L * Fintype.card I))
  have he : _ = crossoverFiniteChannelInnovations I L := funext fun x ↦ funext fun i ↦
    crossoverInnovationChannel_reindex I _ i
  exact he ▸ h

theorem measurePreserving_crossoverGaussianChannelBlock [Nonempty I] {d : ℕ} (hd : 0 < d) (j : ℕ) :
    MeasurePreserving (fun x ↦ crossoverGaussianChannelBlock I d x j) crossoverInfiniteInnovationLaw
      (Measure.pi (fun _ : Fin d × I ↦ gaussianReal 0 1)) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin d × I ↦ gaussianReal 0 1) (crossoverInnovationChannelIndex I d).symm).comp
    (measurePreserving_crossoverGaussianBlock_apply (Nat.mul_pos hd Fintype.card_pos) j)
  have he : _ = (fun x ↦ crossoverGaussianChannelBlock I d x j) := funext fun x ↦ funext fun i ↦
    crossoverInnovationChannel_reindex I _ i
  exact he ▸ h

variable {I} [DecidableEq I]

def crossoverChannelWickTriple {L : ℕ} (a : Fin 3 → ℕ) (b : Fin 3 → I)
    (i : Fin L) (x : Fin L × I → ℝ) : ℝ :=
  crossoverWickTriple (fun r ↦ (((finRotate L).symm^(a r)) i, b r)) x

theorem crossoverChannelWickTriple_retained {L kept gap : ℕ}
    (j : Fin (L/(kept+gap))) (k : Fin kept) (a : Fin 3 → ℕ) (b : Fin 3 → I)
    (ha : ∀ r, a r ≤ gap) (x : ℕ → ℝ) :
    crossoverChannelWickTriple a b (crossoverRetainedWickSite L kept gap (j,k))
      (crossoverFiniteChannelInnovations I L x) =
    crossoverWickTriple (fun r ↦ (crossoverWickBlockOffset k (a r), b r))
      (crossoverGaussianChannelBlock I (kept+gap) x j.val) := by
  let i := crossoverRetainedWickSite L kept gap (j,k)
  let : NeZero L := i.neZero
  let f (s : Fin (kept+gap)) : Fin L := ⟨j.val*(kept+gap)+s.val, by
    calc
      _ < (j.val+1)*(kept+gap) := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left s.isLt _
      _ ≤ (L/(kept+gap))*(kept+gap) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      _ ≤ L := Nat.div_mul_le_self _ _⟩
  let F : (Fin (kept+gap) × I) ↪ (Fin L × I) :=
    ⟨fun p ↦ (f p.1,p.2), fun p q h ↦ Prod.ext
      (Fin.ext (Nat.add_left_cancel (congrArg (fun r : Fin L × I ↦ r.1.val) h)))
      (congrArg (fun r : Fin L × I ↦ r.2) h)⟩
  have h (r : Fin 3) : ((finRotate L).symm^(a r)) i = f (crossoverWickBlockOffset k (a r)) := by
    have hi : i.val = j.val*(kept+gap)+gap+k.val := rfl
    have har : a r ≤ i.val := by have h₀ := ha r; omega
    have hVal : (Fin.ofNat L (a r)).val = a r := Nat.mod_eq_of_lt (har.trans_lt i.isLt)
    rw [finRotate_symm_pow_apply_sub_cast]
    apply Fin.ext
    rw [Fin.sub_val_of_le (by change (Fin.ofNat L (a r)).val ≤ i.val; rwa [hVal]), hVal, hi]
    change j.val*(kept+gap)+gap+k.val-a r=j.val*(kept+gap)+(gap+k.val-a r)
    have h₀ := ha r
    omega
  have hF : crossoverFiniteChannelInnovations I L x ∘ F =
      crossoverGaussianChannelBlock I (kept+gap) x j.val := by
    funext p
    unfold crossoverFiniteChannelInnovations crossoverGaussianChannelBlock
      crossoverFiniteInnovations crossoverGaussianBlock
    change x (crossoverInnovationChannelIndex I L (f p.1,p.2)).val =
      x (j.val * ((kept+gap) * Fintype.card I) + (crossoverInnovationChannelIndex I (kept+gap) p).val)
    rw [crossoverInnovationChannelIndex_val, crossoverInnovationChannelIndex_val]
    congr 1
    change (j.val*(kept+gap)+p.1.val)*Fintype.card I + (Fintype.equivFin I p.2).val = _
    ring
  rw [← hF, ← crossoverWickTriple_embedding]
  unfold crossoverChannelWickTriple
  congr 1
  funext r
  exact Prod.ext (h r) rfl

end NHBandPoisson
