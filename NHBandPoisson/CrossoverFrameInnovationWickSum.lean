module

public import NHBandPoisson.CrossoverFilteredWickScoreExpansion
public import NHBandPoisson.CrossoverWickSiteVariance

/-! Express the real part of the positive Wick cubic as a fixed-rank
family of lagged Wick triples, with explicit coefficients. -/

@[expose] public noncomputable section

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "A[" k "]" => Fin 2 × K[k]
local notation "B[" k "]" => (Fin 3 → A[k]) × (Fin 3 → Fin 2)

abbrev CrossoverCubicWickComponent (k : ℕ) := B[k] × (Fin 2 × Fin 2 × Fin 2)

abbrev CrossoverCubicWickTerm (k : ℕ) := CrossoverCubicWickComponent k × (ℕ × ℕ × ℕ)

def crossoverCubicWickTerms (k : ℕ) (T : Finset ℕ) : Finset (CrossoverCubicWickTerm k) :=
  (Finset.univ ×ˢ Finset.univ) ×ˢ (T ×ˢ (T ×ˢ T))

def crossoverCubicWickReadout {k L : ℕ} (b : CrossoverCubicWickTerm k) :
    Fin 3 → Fin L ↪ (Fin L × K[k]) := fun d ↦
  let a := crossoverFrameCubicComplexIndex b.1.1 d
  let n := (![b.2.1, b.2.2.1, b.2.2.2] : Fin 3 → ℕ) d
  let r := (![b.1.2.1, b.1.2.2.1, b.1.2.2.2] : Fin 3 → Fin 2) d
  ⟨fun i ↦ (((finRotate L).symm^(n+a.1.val)) i, crossoverOrientedComponentRealLabel a.2 r),
    fun _ _ h ↦ ((finRotate L).symm^(n+a.1.val)).injective (congrArg Prod.fst h)⟩

def crossoverCubicWickComponentCoefficient {k : ℕ} (q : ℝ)
    (b : CrossoverCubicWickComponent k) : ℝ :=
  let r := crossoverFrameCubicComplexIndex b.1
  if crossoverFrameCubicBalanced r then
    (crossoverFrameCubicComplexWeight k q b.1 *
      crossoverOrientedComponentRealWeight (r 0).2 b.2.1 *
      crossoverOrientedComponentRealWeight (r 1).2 b.2.2.1 *
      crossoverOrientedComponentRealWeight (r 2).2 b.2.2.2).re
  else 0

def crossoverCubicWickCoefficient {k : ℕ} (q : ℝ) (w : ℕ → ℝ)
    (b : CrossoverCubicWickTerm k) : ℝ :=
  crossoverCubicWickComponentCoefficient q b.1 * (w b.2.1 * w b.2.2.1 * w b.2.2.2)

def crossoverFrameInnovationWickSumOn {k L : ℕ} (q : ℝ) (T : Finset ℕ)
    (w : ℕ → ℝ) (S : Finset (Fin L)) (x : Fin L × K[k] → ℝ) : ℝ :=
  ∑ b ∈ crossoverCubicWickTerms k T, crossoverCubicWickCoefficient q w b *
    ∑ i ∈ S, crossoverWickTriple (fun r ↦ crossoverCubicWickReadout b r i) x

set_option maxHeartbeats 8400000 in
theorem re_crossoverFrameCubicWickScore_eq_innovation_sum {k n : ℕ}
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hBulk : q ≤ 1 - δ)
    (hn : 1 ≤ n) (x : Fin (n+1) × K[k] → ℝ) :
    let L := n+1
    let T := Finset.range L
    let w := crossoverScalarARWeight q L
    (crossoverFrameCubicWickScore q (crossoverCubicAdjacentCovariance q L)
      (crossoverFilteredFrameField T w x)).re =
      crossoverFrameInnovationWickSumOn q T w Finset.univ x := by
  intro L T w
  unfold crossoverFrameCubicWickScore crossoverFrameInnovationWickSumOn crossoverCubicWickTerms
  rw [Complex.re_sum, Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let r := crossoverFrameCubicComplexIndex b
  let c (j : Fin 3) := crossoverOrientedComponentRealWeight (r j).2
  let W := crossoverFrameCubicComplexWeight k q b
  by_cases hb : crossoverFrameCubicBalanced r
  · let u (a : Fin 3) (d : Fin 2) (i : Fin L) (j : ℕ) :=
      ((((finRotate L).symm)^(j+(r a).1.val)) i, crossoverOrientedComponentRealLabel (r a).2 d)
    have hRead (i : Fin L) (a b₀ b₁ : Fin 2) (j : ℕ × ℕ × ℕ) :
        (fun d ↦ crossoverCubicWickReadout ((b, a, b₀, b₁), j) d i) =
          ![u 0 a i j.1, u 1 b₀ i j.2.1, u 2 b₁ i j.2.2] := by
      funext d
      fin_cases d <;> rfl
    have he (i : Fin L) : crossoverCubicWickMonomial (crossoverCubicAdjacentCovariance q L)
        (crossoverFrameCubicComplexIndex b)
        (fun d ↦ crossoverCubicLocalComponent (crossoverFilteredFrameField T w x) i
          (crossoverFrameCubicComplexIndex b d)) =
        ∑ a : Fin 2, ∑ b₀ : Fin 2, ∑ b₁ : Fin 2, c 0 a * c 1 b₀ * c 2 b₁ *
          ((∑ j ∈ T ×ˢ (T ×ˢ T), w j.1 * w j.2.1 * w j.2.2 *
            crossoverWickTriple ![u 0 a i j.1, u 1 b₀ i j.2.1, u 2 b₁ i j.2.2] x : ℝ) : ℂ) :=
      crossoverFilteredOrientedCubicWick_eq_innovation_sum hq hδ hδ' hBulk hn r x i
    have hcoef (a b₀ b₁ : Fin 2) (j : ℕ × ℕ × ℕ) :
        crossoverCubicWickCoefficient q w ((b, a, b₀, b₁), j) =
          (W * c 0 a * c 1 b₀ * c 2 b₁).re * (w j.1 * w j.2.1 * w j.2.2) :=
      by simp [crossoverCubicWickCoefficient, crossoverCubicWickComponentCoefficient, r, hb, W, c]
    simp only [show crossoverFrameCubicBalanced (crossoverFrameCubicComplexIndex b) from hb, ite_true, he,
      Fintype.sum_prod_type]
    have hRe (z : ℂ) (x : ℝ) : (z * (x : ℂ)).re = z.re * x := by simp [Complex.mul_re]
    simp only [hcoef, hRead, Finset.mul_sum, Complex.re_sum, Complex.ofReal_sum, ← mul_assoc, hRe]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
  · simp [crossoverCubicWickCoefficient, crossoverCubicWickComponentCoefficient, r, hb]

end NHBandPoisson
