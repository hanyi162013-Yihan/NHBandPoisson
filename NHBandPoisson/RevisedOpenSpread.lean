module

public import NHBandPoisson.RevisedOpenRow
public import NHBandPoisson.DeterminantForcedCoordinates

/-! Extract forced diagonal coordinates and spread the distinguished
mean uniformly over the unforced rows in its block. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedRing
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedOpen

variable {W n : ℕ} {μ : Fin (n+1) → ℝ}

def baseMatrix (a : Fin W) (μ : Fin (n+1) → ℝ) (j : Insertion n) (b : Fin (n+1)) :
    BandMatrix W (n+1) :=
  Matrix.of fun c d ↦ if c.2=a ∧ d.2=a then
    bondBase a μ j b (finRotate _ c.1) (finRotate _ d.1)
  else if c=d ∧ OpenAdjacent b c.1 then 1 else 0

def signal (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n) (b : Fin (n+1)) (c : Site W (n+1)) :=
  if c.2=a then bondSignal a z μ A j b (finRotate _ c.1) else 0

def unforcedMatrix (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r : Site W (n+1)) :=
  let v := signal a z μ A j r.1
  baseMatrix a μ j r.1 + if r.2=a then vecMulVec v (fun c ↦ conj (v c)) else 0

def forcedDiagonal (a : Fin W) (z : ℂ) (r : Site W (n+1)) :=
  if r.2≠a then coordinateMoment r ((3*W*‖z‖^2:ℝ):ℂ) else 0

theorem slot_cancel (a : Fin W) (c : Site W (n+1)) (hc : c.2=a) :
    slot a (finRotate _ c.1)=c := Prod.ext (Equiv.symm_apply_apply _ _) hc.symm

theorem physicalMoment_split (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (A : Finset (Fin (n+1))) (j : Insertion n) (r : Site W (n+1)) :
    physicalMoment a z μ A j r=unforcedMatrix a z μ A j r+forcedDiagonal a z r := by
  ext c d
  have h₀ (c d : Site W (n+1)) (hc : c.2=a ∨ d.2=a) : forcedDiagonal a z r c d=0 := by
    by_cases h : r.2=a
    · simp [forcedDiagonal,h]
    · have hd : ¬(c=r ∧ d=r) := by rintro ⟨rfl,rfl⟩; exact h (hc.elim id id)
      simp [forcedDiagonal,h,coordinateMoment,hd]
  by_cases hc : c.2=a
  · rw [Matrix.add_apply,h₀ c d (.inl hc),add_zero]
    by_cases hd : d.2=a
    · have he := amplitude hn a z hμ A j r (finRotate _ c.1) (finRotate _ d.1)
      rw [slot_cancel a c hc,slot_cancel a d hd] at he
      rw [he]
      by_cases hr : r.2=a <;>
        simp [unforcedMatrix,baseMatrix,signal,hr,hc,hd,vecMulVec_apply]
    · have he := (mixed_zero hn a z hμ A j r d hd (finRotate _ c.1)).1
      rw [slot_cancel a c hc] at he
      rw [he]
      have hne : c≠d := fun h ↦ hd (h ▸ hc)
      by_cases hr : r.2=a <;>
        simp [unforcedMatrix,baseMatrix,signal,hr,hd,hne,vecMulVec_apply]
  by_cases hd : d.2=a
  · rw [Matrix.add_apply,h₀ c d (.inr hd),add_zero]
    have he := (mixed_zero hn a z hμ A j r c hc (finRotate _ d.1)).2
    rw [slot_cancel a d hd] at he
    rw [he]
    have hne : c≠d := fun h ↦ hc (h.symm ▸ hd)
    by_cases hr : r.2=a <;>
      simp [unforcedMatrix,baseMatrix,signal,hr,hc,hne,vecMulVec_apply]
  rw [transverse hn a z hμ A j r c d hc hd]
  have he : c=d ∧ r=c ↔ c=r ∧ d=r := by grind
  by_cases hr : r.2=a
  · have hne : r≠c := fun h ↦ hc (h ▸ hr)
    simp [unforcedMatrix,baseMatrix,signal,hr,hc,hne,forcedDiagonal,vecMulVec_apply]
  · simp [unforcedMatrix,baseMatrix,hr,hc,forcedDiagonal,coordinateMoment,he]

theorem diagonal_expansion (hn : 0<n) (a : Fin W) (z : ℂ) (hμ : ∀ b,0<μ b)
    (A : Finset (Fin (n+1))) (j : Insertion n) :
    determinantMoment (physicalMoment a z μ A j)=
      ∑ s ∈ transverseDiagonalSubsets a,((3*W*‖z‖^2:ℝ):ℂ)^s.card *
        determinantMoment (fun r : Survivors s ↦
          (unforcedMatrix a z μ A j r.val).submatrix Subtype.val Subtype.val) := by
  have he : physicalMoment a z μ A j=fun r ↦ unforcedMatrix a z μ A j r+
      (if r∈possibleForced a (n+1) then coordinateMoment r ((3*W*‖z‖^2:ℝ):ℂ) else 0) := by
    funext r
    rw [physicalMoment_split hn a z hμ]
    simp [forcedDiagonal,possibleForced]
  rw [he,determinantMoment_add_forcedCoordinates _ (possibleForced a (n+1))
    (fun _ ↦ ((3*W*‖z‖^2:ℝ):ℂ)),possibleForced_power]
  simp only [prod_const]

def spreadMatrix (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n) (s : Finset (Site W (n+1))) (r : Survivors s) :=
  let v (c : Survivors s) := signal a z μ A j r.val.1 c.val
  (baseMatrix a μ j r.val.1).submatrix Subtype.val Subtype.val +
    ((survivingBlockRows s r.val.1).card:ℂ)⁻¹ • vecMulVec v (fun c ↦ conj (v c))

theorem spread_mean (a : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (A : Finset (Fin (n+1))) (j : Insertion n)
    {s : Finset (Site W (n+1))} (hs : s∈transverseDiagonalSubsets a) :
    determinantMoment (fun r : Survivors s ↦
      (unforcedMatrix a z μ A j r.val).submatrix Subtype.val Subtype.val)=
      determinantMoment (spreadMatrix a z μ A j s) := by
  let block (r : Survivors s) := r.val.1
  let center := survivingAmplitudeEmbedding a hs
  let M (r : Survivors s) := (baseMatrix a μ j (block r)).submatrix
    (Subtype.val : Survivors s → _) (Subtype.val : Survivors s → _)
  let v b (c : Survivors s) := signal a z μ A j b c.val
  have hM (r t : Survivors s) (h : block r=block t) : M r=M t := by unfold M; rw [h]
  have he (r : Survivors s) : (unforcedMatrix a z μ A j r.val).submatrix
      (Subtype.val : Survivors s → _) (Subtype.val : Survivors s → _)=
      M r + if r=center (block r) then vecMulVec (v (block r)) (fun c ↦ conj (v (block r) c)) else 0 := by
    have h : r=center (block r) ↔ r.val.2=a :=
      ⟨fun h ↦ congrArg (fun p : Survivors s ↦ p.val.2) h, fun h ↦ Subtype.ext (Prod.ext rfl h)⟩
    by_cases hr : r.val.2=a
    · simp only [unforcedMatrix,ite_eq_left hr,ite_eq_left (h.mpr hr)]
      rfl
    · simp only [unforcedMatrix,ite_eq_right hr,ite_eq_right (mt h.mp hr)]
      rfl
  simp_rw [he]
  exact determinantMoment_spread_blockMeans M block center (fun _ ↦ rfl) hM v (fun b c ↦ conj (v b c))

end NHBandPoisson.RevisedOpen
