module

public import NHBandPoisson.RevisedOpenInsertion
public import NHBandPoisson.RevisedRingDeterminant
public import NHBandPoisson.OpenBox

/-! Apply the table weights of (C.5) to the path comparison. We retain
the individual marked summands, since their useful bounds are available
only after averaging over the masses and forced counts. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} {n : ℕ}

/-- The nonnegative error after diagonal comparison and adjugate summation. -/
def markedError (A : Finset (Fin (n+1))) (δ D : ℝ)
    (τ : Fin (n+1) → ℝ) (ε : Fin n → ℝ) (σ σ' : Fin (n+1) → ℝ) :=
  (∑ i ∈ A, (8 * τ i / δ^2) * σ i) + (∑ i ∈ Aᶜ, δ⁻¹ * σ i) +
    D * (∑ e, 32 * ε e * (σ' e.castSucc + σ' e.succ))

theorem diagonal_difference {A : Finset (Fin (n+1))} {δ q : ℝ}
    {b τ σ : Fin (n+1) → ℝ} (hδ : 0 < δ) (hq : δ ≤ 1-q)
    (hσ : ∀ i, 0 ≤ σ i) (hb : ∀ i ∈ A, |b i - (1-q)⁻¹| ≤ 8*τ i/δ^2) :
    |(∑ i ∈ A, b i * σ i) - (∑ i, σ i)/(1-q)| ≤
      (∑ i ∈ A, 8*τ i/δ^2 * σ i) + ∑ i ∈ Aᶜ, δ⁻¹ * σ i := by
  have he :
      (∑ i ∈ A, b i * σ i) - (∑ i, σ i)/(1-q) =
        (∑ i ∈ A, (b i - (1-q)⁻¹)*σ i) - ∑ i ∈ Aᶜ, (1-q)⁻¹ * σ i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [← sum_add_sum_compl A σ]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_nonneg (hσ i)]
    exact mul_le_mul_of_nonneg_right (hb i hi) (hσ i)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hδ.le.trans hq)) (hσ i))]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [one_div] using one_div_le_one_div_of_le hδ hq) (hσ i)

theorem functional_cofactor (L : MvPolynomial I ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ {p r}, Le p r → L p ≤ L r)
    {w : Fin (n+1) → MvPolynomial I ℝ} (hw : ∀ i, Nonneg (w i))
    {A : Finset (Fin (n+1))} (hA : Interval A)
    {B : Fin (n+1) → Block} (hp : ∀ i, (B i).positive)
    (hd : ∀ i ∈ A, (B i).dominant (1/16))
    {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 2) :
    let K := edgeMatrix w B
    let σ := fun i ↦ L (w i * K.det)
    L (cofactorSum K (edgeWeight A w) ε) ≤
      ∑ e, 32 * ε e * (σ e.castSucc + σ e.succ) := by
  have hh := (abs_adj_row hw hA hp (by norm_num : (0:ℝ) < 1/16) hd).1
  have hc (i : Fin (n+1)) : Le (cut A w i) (w i) := by
    unfold cut
    split
    · exact Le.refl _
    · intro m
      simpa using hw i m
  refine (hL (cofactor_bound hw hA hp (by norm_num : (0:ℝ) < 1/16) hd hε)).trans ?_
  rw [map_sum]
  apply sum_le_sum
  intro e _
  rw [functional_C_mul, show 2 * ε e / (1 / 16) = 32 * ε e by ring,
    edgeWeight, add_mul, map_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (hε e).1)
  exact add_le_add (hL ((hc _).mul_right hh)) (hL ((hc _).mul_right hh))

variable {δ q D m : ℝ}
  {A : Finset (Fin (n+1))} {S p s x t τ u μ : Fin (n+1) → ℝ} {ε : Fin n → ℝ}

def pathBlocks (p s x t : Fin (n+1) → ℝ) (q : ℝ) (i : Fin (n+1)) :=
  edgeBlock (p i) (s i) (q * beta (x i) (t i))

/-- Fixed-mass, fixed-forced-count estimate. The input hswitch is the
signed table difference (C.8). The sharp enlarged cutoff appears only
in the last summand of the error. -/
theorem table_comparison (a : Fin (n+1) → ℕ)
    (L : MvPolynomial (Fin (n+1)) ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ {p}, Nonneg p → 0 ≤ L p)
    (hS : ∀ i, 0 ≤ S i) (hA : Interval A)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hbulk : δ ≤ 1-q)
    (hD : 0 ≤ D) (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 2)
    (hps : ∀ i, 0 ≤ p i ∧ 0 ≤ s i ∧ p i + s i ≤ 1)
    (hxt : ∀ i, 0 ≤ x i ∧ 0 ≤ t i)
    (hreg : ∀ i ∈ A, τ i ≤ δ/48 ∧ |p i - 1/3| ≤ τ i ∧ |s i - 1/3| ≤ τ i ∧
      |x i - 1/3| ≤ τ i ∧ |t i - (1-q)| ≤ τ i) :
    let K := edgeMatrix (weightedVar S) (pathBlocks p s x t q)
    let b := fun i ↦ beta (x i) (t i)
    let g := mixedEntry A μ b
    let G := tableFunctional OpenAdjacent a (fun i ↦ a i - 1) m u
    let σ := fun i ↦ L (weightedVar S i * K.det)
    let σ' := fun i ↦ G (weightedVar S i * K.det)
    |L (quadraticAdj K g)| ≤ D * G (cofactorSum K (edgeWeight A (weightedVar S)) ε) →
      |L (spectralPencil K A (weightedVar S) b q g).det - (∑ i, σ i) / (1-q)| ≤
        (∑ i ∈ A, 8*τ i/δ^2 * σ i) + (∑ i ∈ Aᶜ, δ⁻¹ * σ i) +
          D * (∑ e, 32 * ε e * (σ' e.castSucc + σ' e.succ)) := by
  intro K b g G σ σ' hswitch
  have hpos (i) : (pathBlocks p s x t q i).positive := by
    obtain ⟨hp,hs,hp'⟩ := hps i
    obtain ⟨hx,ht⟩ := hxt i
    exact edgeBlock_positive hp hs hp' (mul_nonneg hq (div_nonneg
      (mul_nonneg (by norm_num) hx) ht))
  have hlocal (i) (hi : i ∈ A) : (pathBlocks p s x t q i).dominant (1/16) ∧
      |b i - (1-q)⁻¹| ≤ 8 * τ i / δ^2 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hreg i hi
    exact edgeBlock_cutoff hδ hq hbulk h₁ h₂ h₃ h₄ h₅
  have hd := fun i hi ↦ (hlocal i hi).1
  have hw (i) : Nonneg (weightedVar S i) := (Nonneg.const (hS i)).mul (Nonneg.var i)
  have hh : Nonneg K.det := (abs_adj_row hw hA hpos (by norm_num : (0:ℝ)<1/16) hd).1
  have hσ (i) : 0 ≤ σ i := hL ((hw i).mul hh)
  have hc := functional_cofactor G (fun h ↦ tableFunctional_mono h) hw hA hpos hd hε
  rw [det_spectralPencil, map_sub, map_sum, functional_C_mul]
  simp only [border_mark, functional_C_mul]
  rw [sub_right_comm]
  apply (abs_sub _ _).trans
  apply add_le_add (diagonal_difference hδ hbulk hσ (fun i hi ↦ (hlocal i hi).2))
  rw [abs_mul, abs_of_nonneg hq]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : q ≤ 1)).trans
    (hswitch.trans (mul_le_mul_of_nonneg_left hc hD))

end NHBandPoisson.RevisedOpen
