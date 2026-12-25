module

public import NHBandPoisson.RevisedOpenWeighted
public import NHBandPoisson.RevisedOpenCancellation

/-! The path comparison at fixed masses and forced counts. Both terms
use the actual coefficient functionals. The only switch inputs are local
tests on entries of tables at distance at most two from the cutoff. -/

@[expose] public noncomputable section

open Finset Matrix MvPolynomial
open NHBandPoisson.ColumnPoly NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ}

def ends (A : Finset (Fin (n+1))) (e : Fin n) : Endpoints (Fin (n+1)) :=
  ⟨fun b ↦ if b then e.castSucc else e.succ,
   if e.castSucc ∈ A then e.castSucc else e.succ⟩

def signedWeight (A : Finset (Fin (n+1))) (μ b : Fin (n+1) → ℝ) (e : Fin n) (s : Bool) :=
  if s then if e.castSucc ∈ A then μ e.succ * b e.castSucc else 0
  else if e.succ ∈ A then -(μ e.castSucc * b e.succ) else 0

def markWeight (A : Finset (Fin (n+1))) (S : Fin (n+1) → ℝ) (e : Fin n) (s : Bool) :=
  if (ends A e).site s ∈ A then S ((ends A e).site s) else 0

variable {A : Finset (Fin (n+1))} {S μ b : Fin (n+1) → ℝ}

theorem ends_supported (A : Finset (Fin (n+1))) (e : Fin n) :
    (ends A e).supported OpenAdjacent := by
  intro i
  cases i <;> simp only [ends, OpenAdjacent, Bool.false_eq_true, ite_false, ite_true]
    <;> split <;> simp

theorem mark_nonneg (A : Finset (Fin (n+1))) (hS : ∀ i, 0 ≤ S i) (e : Fin n) (s : Bool) :
    0 ≤ markWeight A S e s := by
  unfold markWeight
  split <;> first | exact hS _ | exact le_rfl

theorem mark_term (e : Fin n) :
    (ends A e).term (markWeight A S e) = edgeWeight A (weightedVar S) e := by
  by_cases h : e.castSucc ∈ A <;> by_cases h' : e.succ ∈ A <;>
    simp [Endpoints.term,markWeight,ends,edgeWeight,weightedVar,cut,h,h']

theorem signed_term (e : Fin n) :
    (ends A e).term (signedWeight A μ b e) = mixedEntry A μ b e := by
  by_cases h : e.castSucc ∈ A <;> by_cases h' : e.succ ∈ A <;>
    simp [Endpoints.term,signedWeight,ends,mixedEntry,cut,h,h',sub_eq_add_neg]

variable {δ q K m : ℝ} {p s x t τ u : Fin (n+1) → ℝ} {ε : Fin n → ℝ}
  {χ : Table (Fin (n+1)) → ℝ}

theorem sharp_nonneg {I : Type*} [Fintype I] (P : I → I → Prop) [DecidableRel P]
    (m : ℝ) (u : I → ℝ) (B : Table I) : 0 ≤ sharp P m u B := by
  unfold sharp
  split <;> simp

theorem path_switch (a t : Fin (n+1) → ℕ)
    (h : SwitchBounds OpenAdjacent (ends A) (signedWeight A μ b)
      (markWeight A S) χ (sharp OpenAdjacent m u) K ε)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n+1)) ℝ)) :
    |functional OpenAdjacent a t χ (quadraticAdj M (mixedEntry A μ b))| ≤
      10*K^2 * tableFunctional OpenAdjacent a t m u
        (cofactorSum M (edgeWeight A (weightedVar S)) ε) := by
  simpa only [quadraticAdj,cofactorSum,mark_term,signed_term,functional_sharp] using
    h.quadratic a t (fun i j ↦ M.adjugate i j)

/-- C.3–C.5 for the restricted spectral column and the full marked insertion. -/
theorem local_comparison (a : Fin (n+1) → ℕ)
    (hχ : ∀ B, 0 ≤ χ B) (hS : ∀ i, 0 ≤ S i) (hA : Interval A)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hbulk : δ ≤ 1-q)
    (hε : ∀ i, ε i ≤ 2)
    (hps : ∀ i, 0 ≤ p i ∧ 0 ≤ s i ∧ p i + s i ≤ 1)
    (hxt : ∀ i, 0 ≤ x i ∧ 0 ≤ t i)
    (hreg : ∀ i ∈ A, τ i ≤ δ/48 ∧ |p i - 1/3| ≤ τ i ∧ |s i - 1/3| ≤ τ i ∧
      |x i - 1/3| ≤ τ i ∧ |t i - (1-q)| ≤ τ i)
    (h : SwitchBounds OpenAdjacent (ends A)
      (signedWeight A μ (fun i ↦ beta (x i) (t i))) (markWeight A S) χ (sharp OpenAdjacent m u) K ε) :
    let M := edgeMatrix (weightedVar S) (pathBlocks p s x t q)
    let b := fun i ↦ beta (x i) (t i)
    let L := functional OpenAdjacent a (fun i ↦ a i - 1) χ
    let G := tableFunctional OpenAdjacent a (fun i ↦ a i - 1) m u
    let σ := fun i ↦ L (weightedVar S i * M.det)
    let σ' := fun i ↦ G (weightedVar S i * M.det)
    |L (spectralPencil M A (weightedVar S) b q (mixedEntry A μ b)).det - (∑ i, σ i)/(1-q)| ≤
      markedError A δ (10*K^2) τ ε σ σ' :=
  table_comparison a (functional _ _ _ χ) (fun hp ↦ functional_nonneg hχ hp)
    hS hA hδ hq hbulk (by positivity) (fun i ↦ ⟨h.scale i,hε i⟩) hps hxt hreg
    (path_switch _ _ h _)

end NHBandPoisson.RevisedOpen
