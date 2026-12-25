module

public import NHBandPoisson.RevisedRingAveragedCofactor
public import NHBandPoisson.RevisedOpenTables

/-! Two column insertions on the ring, retaining the constraint parameter
through the bordered determinant expansion. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedOpen
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The determinant with spectral column, after extracting the coefficient
of the rank-one term enforcing the zero sum of the increments. -/
def spectral (K : Square R n) (p q : R) (g : Fin n → R) : R :=
  (border (pencil K) (Polynomial.C p) (fun i ↦ -Polynomial.C q * Polynomial.C (g i))
    (fun i ↦ -1 * Polynomial.C (g i))).det.coeff 1

def mixed (K : Square R n) (g : Fin n → R) :=
  ∑ i, ∑ j, g i * g j * constrainedAdj K i j

theorem spectral_eq (K : Square R n) (p q : R) (g : Fin n → R) :
    spectral K p q g = p * constrainedDet K - q * mixed K g := by
  rw [spectral, border_mixed, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, constrainedDet, mixed, quadraticAdj]
  simp only [Polynomial.finsetSum_coeff, ← map_mul, Polynomial.coeff_C_mul, constrainedAdj]

theorem mark_eq (K : Square R n) (p : R) :
    (border (pencil K) (Polynomial.C p) 0 0).det.coeff 1 = p * constrainedDet K := by
  rw [border_mark, Polynomial.coeff_C_mul, constrainedDet]

variable [NeZero n] {μ S b : Fin n → ℝ} {m η κ : ℝ} {u : Fin n → ℝ}
  {χ : Table (Fin n) → ℝ}

def ends (i : Fin n) : Endpoints (Fin n) := ⟨fun s ↦ if s then i else i+1, i⟩

def signedWeight (μ b : Fin n → ℝ) (i : Fin n) (s : Bool) : ℝ :=
  if s then μ (i+1) * b i else -(μ i * b (i+1))

def markWeight (S : Fin n → ℝ) (i : Fin n) (s : Bool) := S ((ends i).site s)

def mixedEntry (μ b : Fin n → ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  C (μ (i+1) * b i) * X i - C (μ i * b (i+1)) * X (i+1)

theorem ends_supported (i : Fin n) : (ends i).supported Adjacent := by
  intro s
  cases s <;> simp [ends,adjacent_iff_add_one]

theorem mark_term (i : Fin n) : (ends i).term (markWeight S i) = edgeVar S i := by
  simp [Endpoints.term,markWeight,ends,edgeVar,weightedVar]

theorem signed_term (i : Fin n) : (ends i).term (signedWeight μ b i) = mixedEntry μ b i := by
  simp [Endpoints.term,signedWeight,ends,mixedEntry,sub_eq_add_neg]

theorem ring_switch (a t : Fin n → ℕ)
    (h : SwitchBounds Adjacent ends (signedWeight μ b) (markWeight S) χ
      (sharp Adjacent m u) κ (fun _ ↦ η)) (K : EdgeMat (Fin n) n) :
    |functional Adjacent a t χ (mixed K (mixedEntry μ b))| ≤
      10*κ^2 * η^2 * tableFunctional Adjacent a t m u (cofactorSum K (edgeVar S)) := by
  have he :
      (∑ i, ∑ j, C (η * η) * (edgeVar S i * edgeVar S j * absCoeff (constrainedAdj K i j))) =
        C (η^2) * cofactorSum K (edgeVar S) := by
    unfold cofactorSum
    simp only [sum_mul, mul_sum, sq]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hh := h.quadratic a t (constrainedAdj K)
  simp only [mark_term,signed_term,functional_sharp,he,functional_C_mul] at hh
  rw [mul_assoc (10*κ^2)]
  exact hh

theorem mixed_bound (a t : Fin n → ℕ) {c D L : ℝ} {B : Fin n → Block} (hn : 1 < n)
    (hc : 0 < c) (hD : 0 < D) (hS : ∀ i, 0 ≤ S i) (hB : ∀ i, Margins (B i) c D)
    (hη : 0 < η) (hL : 0 ≤ L) (hsize : η⁻¹ ≤ (n:ℝ)) (hm : ∀ i, u i < m)
    (hr : ∀ i, S i * (m+u i+1) ≤ (1+L*η) * S (i+1) * (m-u i))
    (h : SwitchBounds Adjacent ends (signedWeight μ b) (markWeight S) χ
      (sharp Adjacent m u) κ (fun _ ↦ η)) :
    let K := ringMatrix (weightedVar S) B
    |functional Adjacent a t χ (mixed K (mixedEntry μ b))| ≤
      (10*κ^2 * (2*D*signPrice c D) / c^2) * η^2 * (1+Real.exp L*η*n) *
        tableFunctional Adjacent a t m (fun i ↦ u i + 1) (constrainedDet K * ∑ i, weightedVar S i) := by
  have hh := ring_cofactor_average a t hn hc hD hS hB hη hL hsize hm hr
  have h₁ := (le_div_iff₀' (sq_pos_of_pos hc)).mpr hh
  exact ((ring_switch a t h _).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq (by ring)

end NHBandPoisson.RevisedRing
