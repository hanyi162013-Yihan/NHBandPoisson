module

public import NHBandPoisson.RevisedRingVariance

/-! The actual Gaussian row after conditioning, forcing transverse
coordinates and spreading the mean is a direct sum. The entry variance
factors out of both blocks. -/

@[expose] public noncomputable section

open Matrix Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} (hn : 3 ≤ n+1) (a : Fin W) (z : ℂ) {μ : Fin (n+1) → ℝ}
    (hμ : ∀ k, 0<μ k) (hb : μ 0=1) (y : ℝ) {s : Finset (Site W (n+1))}
    (hs : s ∈ transverseDiagonalSubsets a)

include hn hμ hb

theorem spread_amplitude (r : Survivors s) :
    let f := alignedProfile μ s z
    (spreadPerturbed 0 a z μ y hs r).submatrix (survivingAmplitudeEmbedding a hs)
      (survivingAmplitudeEmbedding a hs) =
      (entryVariance W : ℂ) • pullSites (f.complexForms z y r.val.1) := by
  intro f
  let e := survivingAmplitudeEmbedding a hs
  let k := r.val.1
  have hM : (spreadAlignedMoments 0 a z μ s r).submatrix e e =
      alignedAmplitudeScale a μ k • normalizedAlignedAmplitudeMoment 0 a z μ s k :=
    spreadAlignedMoments_amplitudeSubmatrix _ _ _ _ hμ hb hs r
  have hA : alignedAmplitudeScale a μ k = entryVariance W * f.S k := by
    rw [alignedAmplitudeScale,aligned_S hn a hμ s z]
  have hc (d : ℂ) : (coordinateMoment (e 0) d).submatrix e e = coordinateMoment 0 d := by
    ext i j
    simp [coordinateMoment,e.injective.eq_iff]
  change (spreadAlignedMoments 0 a z μ s r).submatrix e e +
      (coordinateMoment (e 0) (slotVariance a μ y k)).submatrix e e = _
  rw [hc,hM,pullSites_complex hn a hμ s z,slotVariance,hA]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,Matrix.add_apply,coordinateMoment,
    Matrix.of_apply,Complex.ofReal_mul,k,f]
  split <;> ring

theorem spread_block (r : Survivors s) :
    let f := alignedProfile μ s z
    (spreadPerturbed 0 a z μ y hs r).submatrix (slotEquiv a hs) (slotEquiv a hs) =
      (entryVariance W : ℂ) • directSumForms Adjacent (pullSites ∘ f.complexForms z y)
        (colLabel a s) r.val.1 := by
  intro f
  let e := survivingAmplitudeEmbedding a hs
  have hn' (i : Transverse a s) : i.val ≠ e 0 :=
    fun h ↦ transverse_not_center a i (congrArg (fun j : Survivors s ↦ j.val.2) h)
  have h₁ (i : Fin (n+1)) (j : Transverse a s) :
      spreadAlignedMoments 0 a z μ s r (e i) j.val = 0 :=
    spread_cross a _ _ μ hμ hb _ _ _ fun h ↦ transverse_not_center a j (h.mp rfl)
  have h₂ (i : Transverse a s) (j : Fin (n+1)) :
      spreadAlignedMoments 0 a z μ s r i.val (e j) = 0 :=
    spread_cross a _ _ μ hμ hb _ _ _ fun h ↦ transverse_not_center a i (h.mpr rfl)
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg (fun A ↦ A i j) (spread_amplitude hn a z hμ hb y hs r)
    | inr j =>
      change spreadPerturbed 0 a z μ y hs r (e i) j.val = (entryVariance W : ℂ) * 0
      simp [spreadPerturbed,coordinateMoment,h₁,show j.val ≠ survivingAmplitudeEmbedding a hs 0 from hn' j]
  | inr i =>
    cases j with
    | inl j =>
      change spreadPerturbed 0 a z μ y hs r i.val (e j) = (entryVariance W : ℂ) * 0
      simp [spreadPerturbed,coordinateMoment,h₂,show i.val ≠ survivingAmplitudeEmbedding a hs 0 from hn' i]
    | inr j =>
      change spreadPerturbed 0 a z μ y hs r i.val j.val = (entryVariance W : ℂ) *
        Complex.ofReal (transverseForms Adjacent (colLabel a s) r.val.1 i j)
      rw [← spread_transverse a _ z μ hμ hb]
      simp [spreadPerturbed,coordinateMoment,show i.val ≠ survivingAmplitudeEmbedding a hs 0 from hn' i]

def survivingWeight (s : Finset (Site W (n+1))) :=
  let d (i : Fin (n+1)) := (survivingBlockRows s i).card
  (entryVariance W)^Fintype.card (Survivors s) * factorialProduct d *
    factorialProduct (fun i ↦ d i-1)

theorem spread_block_moment :
    let f := alignedProfile μ s z
    determinantMoment (spreadPerturbed 0 a z μ y hs) =
      Complex.ofReal (survivingWeight s * f.smooth (f.perturbedPoly y)) := by
  intro f
  let H := pullSites ∘ f.complexForms z y
  let c := colLabel a s
  let r := rowLabel a s
  have he (i : Fin (n+1) ⊕ Transverse a s) :
      (spreadPerturbed 0 a z μ y hs (slotEquiv a hs i)).submatrix (slotEquiv a hs)
        (slotEquiv a hs) = (entryVariance W : ℂ) • (directSumForms Adjacent H c ∘ r) i := by
    rw [spread_block hn a z hμ hb y hs, slot_label]
    rfl
  have hr : (rowDegree r : Fin (n+1) → ℕ) = f.a :=
    funext fun i ↦ (slot_rows a hs i).trans (aligned_a μ s z i).symm
  have hc : (rowDegree c : Fin (n+1) → ℕ) = (fun i ↦ f.a i-1) :=
    funext fun i ↦ (slot_columns a hs i).trans (by rw [aligned_a μ s z])
  have hh := f.complex_det z (by rfl) y
  rw [← determinantMoment_reindex _ (slotEquiv a hs)]
  simp_rw [he]
  rw [determinantMoment_scaleRows (fun _ ↦ (entryVariance W : ℂ)),prod_const,card_univ,
    Fintype.card_congr (slotEquiv a hs),directSum_moment _ H c r hh,hr,hc]
  have hd : f.a = (fun i ↦ (survivingBlockRows s i).card) := funext (aligned_a μ s z)
  rw [survivingWeight, ← hd]
  change _ * Complex.ofReal (_ * f.smooth (f.perturbedPoly y)) = _
  push_cast
  ring

end NHBandPoisson.RevisedRing
