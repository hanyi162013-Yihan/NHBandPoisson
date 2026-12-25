module

public import NHBandPoisson.RevisedRingSurvivor
public import NHBandPoisson.DeterminantForcedCoordinates

/-! One common finite expansion for the aligned spectral determinant and
the weighted deletion of its spectral column. The parameter y adds a
pure spectral variance with the prescribed block scale. -/

@[expose] public noncomputable section

open Matrix Finset
open scoped ComplexConjugate

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} (b : Fin n) (a : Fin W) (z : ℂ) (μ : Fin n → ℝ) (y : ℝ)
  (hμ : ∀ k, 0<μ k) (hb : μ b=1)

def slotVariance (i : Fin n) := (alignedAmplitudeScale a μ i : ℂ) * y

def perturbedMoment (r : Site W n) :=
  alignedScaledRowMoments b a z μ r + coordinateMoment (b,a) (slotVariance a μ y r.1)

def perturbedBase (r : Site W n) :=
  alignedAmplitudeMeanMoments b a z μ r + coordinateMoment (b,a) (slotVariance a μ y r.1)

include hb in
theorem forced_expansion :
    determinantMoment (perturbedMoment b a z μ y) =
      ∑ s ∈ transverseDiagonalSubsets a, ((‖z‖^2:ℝ):ℂ)^s.card *
        determinantMoment (fun r : Survivors s ↦
          (perturbedBase b a z μ y r.val).submatrix Subtype.val Subtype.val) := by
  let allowed := univ.filter (fun r : Site W n ↦ r.2 ≠ a)
  have hs : allowed.powerset = transverseDiagonalSubsets a := by
    ext s
    simp [allowed,transverseDiagonalSubsets,Finset.subset_iff]
  have he : perturbedMoment b a z μ y = fun r ↦ perturbedBase b a z μ y r +
      (if r ∈ allowed then coordinateMoment r ((‖z‖^2:ℝ):ℂ) else 0) := by
    funext r
    rw [perturbedMoment,perturbedBase,alignedScaledRowMoments_eq_amplitudeMean_add_diagonal b a z μ hb]
    by_cases hr : r.2=a
    · have h₀ : coordinateMoment r 0 = 0 := by ext i j; simp [coordinateMoment]
      simp [allowed,hr,h₀]
    · simp [allowed,hr,add_right_comm]
  rw [he,determinantMoment_add_forcedCoordinates _ allowed (fun _ ↦ ((‖z‖^2:ℝ):ℂ)),hs]
  simp only [prod_const]

def spreadPerturbed {s : Finset (Site W n)} (hs : s ∈ transverseDiagonalSubsets a)
    (r : Survivors s) :=
  spreadAlignedMoments b a z μ s r +
    coordinateMoment (survivingAmplitudeEmbedding a hs b) (slotVariance a μ y r.val.1)

include hμ hb in
theorem spread_expansion {s : Finset (Site W n)} (hs : s ∈ transverseDiagonalSubsets a) :
    determinantMoment (fun r : Survivors s ↦
      (perturbedBase b a z μ y r.val).submatrix Subtype.val Subtype.val) =
    determinantMoment (spreadPerturbed b a z μ y hs) := by
  let e : Survivors s → Site W n := Subtype.val
  let block (r : Survivors s) := r.val.1
  let center := survivingAmplitudeEmbedding a hs
  let M (r : Survivors s) := (centeredAlignedRowMoment b a z μ r.val).submatrix e e +
    coordinateMoment (center b) (slotVariance a μ y (block r))
  let v k (j : Survivors s) := scaledAlignedMean b a z μ (k,a) j.val
  have hM (r t : Survivors s) (h : block r = block t) : M r = M t := by
    unfold M
    rw [centeredAlignedRowMoment_eq_of_block_eq b a z μ hμ hb h,h]
  have hc (x : ℂ) : (coordinateMoment (b,a) x).submatrix e e = coordinateMoment (center b) x := by
    ext i j
    have h (i : Survivors s) : e i = (b,a) ↔ i = center b := by
      change i.val = (center b).val ↔ _
      exact Subtype.coe_inj
    simp [coordinateMoment,h]
  have hadd (A B : BandMatrix W n) :
      (A+B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
  have hl (r : Survivors s) :
      (perturbedBase b a z μ y r.val).submatrix e e = M r +
        if r = center (block r) then vecMulVec (v (block r)) (fun j ↦ conj (v (block r) j)) else 0 := by
    have h : r = center (block r) ↔ r.val.2 = a :=
      ⟨fun h ↦ congrArg (fun j : Survivors s ↦ j.val.2) h, fun h ↦ Subtype.ext (Prod.ext rfl h)⟩
    rw [perturbedBase,alignedAmplitudeMeanMoments,hadd,hc,
      hadd,add_right_comm]
    by_cases hp : r.val.2 = a
    · rw [ite_eq_left hp,ite_eq_left (h.mpr hp)]
      have he : r.val = (block r,a) := Prod.ext rfl hp
      rw [congrArg (scaledAlignedMean b a z μ) he]
      rfl
    · rw [ite_eq_right hp,ite_eq_right (mt h.mp hp)]
      rfl
  have hR (r : Survivors s) :
      M r + (((univ.filter (fun j ↦ block j=block r)).card : ℂ)⁻¹) •
        vecMulVec (v (block r)) (fun j ↦ conj (v (block r) j)) = spreadPerturbed b a z μ y hs r := by
    unfold M
    rw [add_right_comm]
    rfl
  change determinantMoment (fun r : Survivors s ↦ (perturbedBase b a z μ y r.val).submatrix e e) = _
  simp_rw [hl]
  rw [determinantMoment_spread_blockMeans M block center (fun _ ↦ rfl) hM v
    (fun k j ↦ conj (v k j))]
  simp_rw [hR]

end NHBandPoisson.RevisedRing
