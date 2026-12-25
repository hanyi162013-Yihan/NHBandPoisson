module

public import NHBandPoisson.CrossoverWickBlockCLT
public import NHBandPoisson.CrossoverWickTripleExpansion
public import NHBandPoisson.CrossoverPinnedScalarQuarticGaussian

/-! The retained sites of the cyclic cubic are exactly a sum of
Wick polynomials on disjoint blocks of Gaussian innovations. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

def crossoverFiniteInnovations (L : ℕ) (x : ℕ → ℝ) (i : Fin L) : ℝ := x i.val

theorem measurePreserving_crossoverFiniteInnovations (L : ℕ) :
    MeasurePreserving (crossoverFiniteInnovations L) crossoverInfiniteInnovationLaw
      (crossoverGaussianBlockLaw L) := by
  let S := Finset.range L
  let e : Fin L ≃ S := Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_range.symm)
  have hS : MeasurePreserving S.restrict crossoverInfiniteInnovationLaw
      (Measure.pi fun _ : S ↦ gaussianReal 0 1) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  exact (measurePreserving_piCongrLeft (fun _ : Fin L ↦ gaussianReal 0 1) e.symm).comp hS

theorem crossoverWickTriple_embedding {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : I ↪ J) (u : Fin 3 → I) (x : J → ℝ) :
    crossoverWickTriple (f ∘ u) x = crossoverWickTriple u (x ∘ f) := by
  simp only [crossoverWickTriple_eq_cubic_sub,Function.comp_apply,f.injective.eq_iff]

def crossoverRetainedWickSite (L kept gap : ℕ) :
    Fin (L/(kept+gap)) × Fin kept ↪ Fin L where
  toFun p := ⟨p.1.val*(kept+gap)+gap+p.2.val,by
    have hk := p.2.isLt
    calc
      _ < (p.1.val+1)*(kept+gap) := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ (L/(kept+gap))*(kept+gap) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt p.1.isLt)
      _ ≤ L := Nat.div_mul_le_self _ _⟩
  inj' := by
    intro p q h
    let d := kept+gap
    have hp : gap+p.2.val<d := by have hk := p.2.isLt; omega
    have hq : gap+q.2.val<d := by have hk := q.2.isLt; omega
    let : NeZero d := ⟨(Nat.zero_le _ |>.trans_lt hp).ne'⟩
    have he : (Nat.divModEquiv d).symm (p.1.val,⟨gap+p.2.val,hp⟩) =
        (Nat.divModEquiv d).symm (q.1.val,⟨gap+q.2.val,hq⟩) := by
      change p.1.val*d+(gap+p.2.val)=q.1.val*d+(gap+q.2.val)
      simpa only [Nat.add_assoc] using congrArg Fin.val h
    have he' := (Nat.divModEquiv d).symm.injective he
    apply Prod.ext
    · exact Fin.ext (congrArg (fun z : ℕ × Fin d ↦ z.1) he')
    · exact Fin.ext (Nat.add_left_cancel (congrArg (fun z : ℕ × Fin d ↦ z.2.val) he'))

def crossoverRetainedWickSites (L kept gap : ℕ) : Finset (Fin L) :=
  Finset.univ.map (crossoverRetainedWickSite L kept gap)

theorem card_crossoverOmittedWickSites (L kept gap : ℕ) :
    (Finset.univ \ crossoverRetainedWickSites L kept gap).card =
      (L/(kept+gap))*gap+L%(kept+gap) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),crossoverRetainedWickSites,Finset.card_map,
    Finset.card_univ,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have h := Nat.div_add_mod' L (kept+gap)
  rw [Nat.mul_add] at h
  omega

def crossoverWickBlockOffset {kept gap : ℕ} (k : Fin kept) (lag : ℕ) : Fin (kept+gap) :=
  ⟨gap+k.val-lag, (Nat.sub_le _ _).trans_lt (by have hk := k.isLt; omega)⟩

theorem crossoverShiftedWickTriple_retained {L kept gap : ℕ}
    (j : Fin (L/(kept+gap))) (k : Fin kept) (a : Fin 3 → ℕ) (ha : ∀ r, a r≤gap) (x : ℕ → ℝ) :
    crossoverShiftedWickTriple (finRotate L).symm a (crossoverRetainedWickSite L kept gap (j,k))
      (crossoverFiniteInnovations L x) =
    crossoverWickTriple (fun r ↦ crossoverWickBlockOffset k (a r))
      (crossoverGaussianBlock (kept+gap) x j.val) := by
  let i := crossoverRetainedWickSite L kept gap (j,k)
  let : NeZero L := i.neZero
  let f : Fin (kept+gap) ↪ ℕ :=
    ⟨fun s ↦ j.val*(kept+gap)+s.val,fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)⟩
  have he (s : Fin (kept+gap)) : f s<L := by
    have hs := s.isLt
    change j.val*(kept+gap)+s.val<L
    calc
      _ < (j.val+1)*(kept+gap) := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left hs _
      _ ≤ (L/(kept+gap))*(kept+gap) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      _ ≤ L := Nat.div_mul_le_self _ _
  let F : Fin (kept+gap) ↪ Fin L := ⟨fun s ↦ ⟨f s,he s⟩,fun _ _ h ↦ f.injective (congrArg Fin.val h)⟩
  have h (r : Fin 3) : ((finRotate L).symm^(a r)) i = F (crossoverWickBlockOffset k (a r)) := by
    have hi : i.val=j.val*(kept+gap)+gap+k.val := rfl
    have har : a r ≤ i.val := by have h₀ := ha r; omega
    have har' : a r < L := har.trans_lt i.isLt
    have hVal : (Fin.ofNat L (a r)).val=a r := Nat.mod_eq_of_lt har'
    rw [finRotate_symm_pow_apply_sub_cast]
    apply Fin.ext
    rw [Fin.sub_val_of_le (by change (Fin.ofNat L (a r)).val ≤ i.val; rwa [hVal]),hVal,hi]
    change j.val*(kept+gap)+gap+k.val-a r=j.val*(kept+gap)+(gap+k.val-a r)
    have h₀ := ha r
    omega
  unfold crossoverShiftedWickTriple
  change crossoverWickTriple (fun r ↦ ((finRotate L).symm^(a r)) i) (crossoverFiniteInnovations L x) = _
  simp_rw [h]
  exact crossoverWickTriple_embedding F (fun r ↦ crossoverWickBlockOffset k (a r))
    (crossoverFiniteInnovations L x)

theorem crossoverRetainedWickSum_eq_blocks {K : Type*} {L kept gap : ℕ}
    (B : Finset K) (a : K → Fin 3 → ℕ) (c : K → ℝ) (ha : ∀ b ∈ B, ∀ r, a b r≤gap)
    (x : ℕ → ℝ) :
    (∑ i ∈ crossoverRetainedWickSites L kept gap, ∑ b ∈ B,
      c b*crossoverShiftedWickTriple (finRotate L).symm (a b) i (crossoverFiniteInnovations L x)) =
    ∑ j : Fin (L/(kept+gap)), crossoverWickBlockPolynomial (Finset.univ ×ˢ B)
      (fun p : Fin kept × K ↦ fun r ↦ crossoverWickBlockOffset p.1 (a p.2 r))
      (fun p ↦ c p.2) (crossoverGaussianBlock (kept+gap) x j.val) := by
  rw [crossoverRetainedWickSites,Finset.sum_map,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [crossoverWickBlockPolynomial,Finset.sum_product]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b hb ↦
    congrArg (c b * ·) (crossoverShiftedWickTriple_retained j k _ (ha b hb) x)

end NHBandPoisson
