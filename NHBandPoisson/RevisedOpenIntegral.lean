module

public import NHBandPoisson.RevisedOpenError

/-! Integration over regular mass profiles, forced counts and spectral
locations. The spectral radius may vary across a shrinking disk. -/

@[expose] public noncomputable section

open Finset MeasureTheory
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ}

/-- Data held fixed in C.2–C.5. The masses are μ, the two neighboring
shares are p and s, and x is the share of the central site. -/
structure Fiber (n : ℕ) where
  μ : Fin (n+1) → ℝ
  S : Fin (n+1) → ℝ
  p : Fin (n+1) → ℝ
  s : Fin (n+1) → ℝ
  x : Fin (n+1) → ℝ
  a : Fin (n+1) → ℕ
  W : ℕ
  q : ℝ
  χ : Table (Fin (n+1)) → ℝ
  u : Fin (n+1) → ℝ

namespace Fiber

def t (f : Fiber n) (i : Fin (n+1)) := (f.a i : ℝ) / f.W
def b (f : Fiber n) (i : Fin (n+1)) := beta (f.x i) (f.t i)
def m (f : Fiber n) := f.W * (1-f.q)/3
def matrix (f : Fiber n) := edgeMatrix (weightedVar f.S) (pathBlocks f.p f.s f.x f.t f.q)
def smooth (f : Fiber n) := functional OpenAdjacent f.a (fun i ↦ f.a i - 1) f.χ
def enlarged (f : Fiber n) := tableFunctional OpenAdjacent f.a (fun i ↦ f.a i - 1) f.m f.u

def mark (f : Fiber n) (i : Fin (n+1)) := f.smooth (weightedVar f.S i * f.matrix.det)
def markPlus (f : Fiber n) (i : Fin (n+1)) := f.enlarged (weightedVar f.S i * f.matrix.det)
def markedTarget (f : Fiber n) := (∑ i, f.mark i)/(1-f.q)

def spectral (f : Fiber n) (A : Finset (Fin (n+1))) :=
  f.smooth (spectralPencil f.matrix A (weightedVar f.S) f.b f.q (mixedEntry A f.μ f.b)).det

structure Regular (f : Fiber n) (A : Finset (Fin (n+1))) (δ K : ℝ)
    (τ : Fin (n+1) → ℝ) (ε : Fin n → ℝ) : Prop where
  cutoff : ∀ B, 0 ≤ f.χ B
  rowMass : ∀ i, 0 ≤ f.S i
  radius : 0 ≤ f.q
  bulk : δ ≤ 1 - f.q
  shares : ∀ i, 0 ≤ f.p i ∧ 0 ≤ f.s i ∧ f.p i + f.s i ≤ 1
  center : ∀ i, 0 ≤ f.x i
  typical : ∀ i ∈ A, τ i ≤ δ/48 ∧ |f.p i - 1/3| ≤ τ i ∧ |f.s i - 1/3| ≤ τ i ∧
    |f.x i - 1/3| ≤ τ i ∧ |f.t i - (1-f.q)| ≤ τ i
  switches : SwitchBounds OpenAdjacent (ends A) (signedWeight A f.μ f.b) (markWeight A f.S)
    f.χ (sharp OpenAdjacent f.m f.u) K ε

theorem Regular.estimate {f : Fiber n} {A : Finset (Fin (n+1))} {δ K : ℝ}
    {τ : Fin (n+1) → ℝ} {ε : Fin n → ℝ} (hf : f.Regular A δ K τ ε)
    (hA : Interval A) (hδ : 0 < δ) (hε : ∀ i, ε i ≤ 2) :
    |f.spectral A - f.markedTarget| ≤ markedError A δ (10*K^2) τ ε f.mark f.markPlus :=
  local_comparison f.a hf.cutoff hf.rowMass hA hδ hf.radius hf.bulk hε hf.shares
    (fun i ↦ ⟨hf.center i,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)
    hf.typical hf.switches

end Fiber

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {A : Finset (Fin (n+1))} {δ D : ℝ} {τ : Fin (n+1) → ℝ} {ε : Fin n → ℝ}

theorem integrate_markedError {σ σ' : Ω → Fin (n+1) → ℝ}
    (h : ∀ i, Integrable (fun ω ↦ σ ω i) ν) (h' : ∀ i, Integrable (fun ω ↦ σ' ω i) ν) :
    Integrable (fun ω ↦ markedError A δ D τ ε (σ ω) (σ' ω)) ν ∧
    (∫ ω, markedError A δ D τ ε (σ ω) (σ' ω) ∂ν) =
      markedError A δ D τ ε (fun i ↦ ∫ ω, σ ω i ∂ν) (fun i ↦ ∫ ω, σ' ω i ∂ν) := by
  have ha := fun i ↦ (h i).const_mul (8*τ i/δ^2)
  have hb := fun i ↦ (h i).const_mul δ⁻¹
  have hc := fun e : Fin n ↦ ((h' e.castSucc).add (h' e.succ)).const_mul (32*ε e)
  have hi := integrable_finsetSum A (fun i _ ↦ ha i)
  have hj := integrable_finsetSum Aᶜ (fun i _ ↦ hb i)
  have hk := integrable_finsetSum univ (fun e _ ↦ hc e)
  refine ⟨(hi.add hj).add (hk.const_mul D), ?_⟩
  unfold markedError
  erw [integral_add (hi.add hj) (hk.const_mul D), integral_add hi hj,
    integral_const_mul, integral_finsetSum _ (fun i _ ↦ ha i),
    integral_finsetSum _ (fun i _ ↦ hb i), integral_finsetSum _ (fun e _ ↦ hc e)]
  simp_rw [integral_const_mul, Pi.add_apply,integral_add (h' _) (h' _)]

theorem integrated_comparison {f : Ω → Fiber n} {η θ F K : ℝ} {L : ℕ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hF : 0 ≤ F)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i ≤ envelope η θ F i)
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ envelope η θ F i) (hε' : ∀ i, ε i ≤ 2)
    (hreg : ∀ᵐ ω ∂ν, (f ω).Regular (active (n+1) L) δ K τ ε)
    (hs : Integrable (fun ω ↦ (f ω).spectral (active (n+1) L)) ν)
    (ht : Integrable (fun ω ↦ (f ω).markedTarget) ν)
    (h : ∀ i, Integrable (fun ω ↦ (f ω).mark i) ν)
    (h' : ∀ i, Integrable (fun ω ↦ (f ω).markPlus i) ν)
    (hm : ∀ i, (∫ ω, (f ω).mark i ∂ν) ≤ ((n:ℝ)+1)⁻¹)
    (hm' : ∀ i, (∫ ω, (f ω).markPlus i ∂ν) ≤ ((n:ℝ)+1)⁻¹) :
    |(∫ ω, (f ω).spectral (active (n+1) L) ∂ν) - (∫ ω, (f ω).markedTarget ∂ν)| ≤
      errorConstant L δ (10*K^2) F θ * (η + ((n:ℝ)+1)⁻¹) := by
  obtain ⟨hi,he⟩ := integrate_markedError (A := active (n+1) L) (δ := δ)
    (D := 10*K^2) (τ := τ) (ε := ε) h h'
  rw [← integral_sub hs ht]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hs.sub ht).abs hi ?_).trans ?_)
  · filter_upwards [hreg] with ω hω
    exact hω.estimate (active_interval _ _) hδ hε'
  · rw [he]
    exact markedError_bound hδ (by positivity) hη hθ hθ' hF hτ hε hm hm' L

end NHBandPoisson.RevisedOpen
