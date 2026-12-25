module

public import NHBandPoisson.OpenPathFlatEndpointEnergy
public import NHBandPoisson.PathEnergyDirectionalSum
public import NHBandPoisson.KernelPrefactorDrift
public import NHBandPoisson.QuadraticOpenBulkPrecision

/-! The exact open potential's flat-profile derivatives, including the
two endpoint contributions and a different terminal energy coefficient. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem openPathVertexRatio_start {n : ℕ} (y : Fin (n + 1) → ℝ) :
    openPathVertexRatio y 0 = 1 + Real.exp (y 0) := by
  rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl,
    openPathVertexRatio, openPathVertexLeft_castSucc, openPathVertexRight_castSucc]
  simp [openPathLeftNeighborRatio]

/-- Restriction of the true open potential to a line through the flat profile.
The last vertex is allowed its own spectral coefficient. -/
def openPathFlatLineEnergy {n : ℕ} (q r : ℝ) (h : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  openPathPotential (fun b ↦ if b = Fin.last (n + 1) then r else q) (fun i ↦ t * h i)

def openPathInteriorEnergy (q u v t : ℝ) : ℝ := localEnergy q (t * u) (t * v)

theorem openPathFlatLineEnergy_eq {n : ℕ} (q r : ℝ) (h : Fin (n + 1) → ℝ) (t : ℝ) :
    openPathFlatLineEnergy q r h t =
      openPathEndpointEnergy q (h 0) t +
        ((∑ j : Fin n, openPathInteriorEnergy q (h j.castSucc) (h j.succ) t) +
          openPathEndpointEnergy r (-h (Fin.last n)) t) := by
  let y (i : Fin (n + 1)) := t * h i
  let f (j : Fin (n + 2)) :=
    ratioEnergy (if j = Fin.last (n + 1) then r else q) (openPathVertexRatio y j)
  have h₀ : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro he
    have h := congrArg Fin.val he
    simp at h
  have hl : f 0 = openPathEndpointEnergy q (h 0) t := by
    simp only [f, ite_eq_right h₀, openPathVertexRatio_start, openPathEndpointEnergy, y]
  have hr : f (Fin.last (n + 1)) = openPathEndpointEnergy r (-h (Fin.last n)) t := by
    simp only [f, ite_true, openPathVertexRatio_end, openPathEndpointEnergy, y, mul_neg]
  have hi (j : Fin n) : f j.castSucc.succ = openPathInteriorEnergy q (h j.castSucc) (h j.succ) t := by
    rw [Fin.succ_castSucc]
    simp only [f, ite_eq_right (pathBond_castSucc_ne_last j.succ), openPathVertexRatio_interior,
      localEnergy, openPathInteriorEnergy, y]
  change (∑ j, f j) = _
  rw [Fin.sum_univ_succ f, Fin.sum_univ_castSucc (fun j ↦ f j.succ)]
  simp only [hl, Fin.succ_last, hr, hi]

private theorem hasDerivAt_openPathInteriorEnergy_at_flat (q u v : ℝ) :
    HasDerivAt (openPathInteriorEnergy q u v) ((1 - q) / 3 * (v - u)) 0 := by
  unfold openPathInteriorEnergy
  simpa only [zero_add, zero_mul, neighborhoodRatio, neighborhoodSlope,
    ratioEnergySlope, neg_zero, Real.exp_zero, one_mul, mul_one, neg_add_eq_sub,
    show (1 : ℝ) + 1 + 1 = 3 by norm_num,
    show 1 / (3 : ℝ) - 3 * q / 3 ^ 2 = (1 - q) / 3 by ring] using
    hasDerivAt_localEnergy q 0 0 u v 0

private theorem hasDerivAt_openPathInteriorEnergy_deriv_at_flat (q u v : ℝ) :
    HasDerivAt (deriv (openPathInteriorEnergy q u v))
      ((1 - q) / 3 * (u ^ 2 + v ^ 2) + (2 * q - 1) / 9 * (v - u) ^ 2) 0 := by
  unfold openPathInteriorEnergy
  simpa only [zero_add, zero_mul, localEnergyCurvature_at_flat] using
    hasDerivAt_deriv_localEnergy q 0 0 u v 0

theorem hasDerivAt_openPathFlatLineEnergy (q r : ℝ) {n : ℕ} (h : Fin (n + 1) → ℝ) :
    HasDerivAt (openPathFlatLineEnergy q r h)
      (((2 - 5 * q) / 12) * (h 0 - h (Fin.last n)) + (3 / 4) * (r - q) * h (Fin.last n)) 0 := by
  have hd := (hasDerivAt_openPathEndpointEnergy_at_flat q (h 0)).add
    ((HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ ↦
      hasDerivAt_openPathInteriorEnergy_at_flat q (h j.castSucc) (h j.succ)).add
      (hasDerivAt_openPathEndpointEnergy_at_flat r (-h (Fin.last n))))
  rw [funext (openPathFlatLineEnergy_eq q r h)]
  convert hd using 1
  have hS := Fin.sum_univ_succ h
  have hT := Fin.sum_univ_castSucc h
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h := show (∑ j : Fin n, h j.succ) - (∑ j : Fin n, h j.castSucc) =
      h (Fin.last n) - h 0 by linarith only [hS, hT]
  rw [h]
  ring

theorem hasDerivAt_deriv_openPathFlatLineEnergy (q r : ℝ) {n : ℕ} (h : Fin (n + 1) → ℝ) :
    HasDerivAt (deriv (openPathFlatLineEnergy q r h))
      (h ⬝ᵥ (quadraticOpenBulkPrecision q n *ᵥ h) +
        ((4 * q - 1) / 12) * ((h 0) ^ 2 + (h (Fin.last n)) ^ 2)) 0 := by
  let L := openPathEndpointEnergy q (h 0)
  let R := openPathEndpointEnergy r (-h (Fin.last n))
  let U (j : Fin n) := openPathInteriorEnergy q (h j.castSucc) (h j.succ)
  have hD (t : ℝ) : HasDerivAt (openPathFlatLineEnergy q r h)
      (deriv L t + ((∑ j, deriv (U j) t) + deriv R t)) t := by
    have hl : HasDerivAt L (deriv L t) t :=
      (hasDerivAt_openPathEndpointEnergy q (h 0) t).differentiableAt.hasDerivAt
    have hr : HasDerivAt R (deriv R t) t :=
      (hasDerivAt_openPathEndpointEnergy r (-h (Fin.last n)) t).differentiableAt.hasDerivAt
    have hu (j : Fin n) : DifferentiableAt ℝ (U j) t := by
      change DifferentiableAt ℝ (fun s ↦ localEnergy q (s * h j.castSucc) (s * h j.succ)) t
      simpa only [zero_add] using
        (hasDerivAt_localEnergy q 0 0 (h j.castSucc) (h j.succ) t).differentiableAt
    rw [funext (openPathFlatLineEnergy_eq q r h)]
    exact hl.add ((HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ ↦ (hu j).hasDerivAt).add hr)
  rw [funext fun t ↦ (hD t).deriv]
  have hd := (hasDerivAt_deriv_openPathEndpointEnergy_at_flat q (h 0)).add
    ((HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ ↦
       hasDerivAt_openPathInteriorEnergy_deriv_at_flat q (h j.castSucc) (h j.succ)).add
      (hasDerivAt_deriv_openPathEndpointEnergy_at_flat r (-h (Fin.last n))))
  convert hd using 1
  rw [quadraticOpenBulkPrecision_dotProduct]
  simp_rw [openIncrementDifferenceMatrix_mulVec, Finset.sum_add_distrib, ← Finset.mul_sum, neg_sq]
  have hS := Fin.sum_univ_succ (fun j ↦ (h j) ^ 2)
  have hT := Fin.sum_univ_castSucc (fun j ↦ (h j) ^ 2)
  have he : (∑ j : Fin n, ((h j.castSucc) ^ 2 + (h j.succ) ^ 2)) =
      2 * (∑ j, (h j) ^ 2) - ((h 0) ^ 2 + (h (Fin.last n)) ^ 2) := by
    rw [Finset.sum_add_distrib]
    linarith only [hS, hT]
  rw [he]
  ring

end NHBandPoisson
