module

public import NHBandPoisson.CrossoverPositiveTracePairCovariance
public import NHBandPoisson.CrossoverPositiveQuarticWalkContraction

/-! The oriented covariance factors use rational entry weights and
only the two real covariance parameters. This gives an exact
arithmetic form for evaluating the finite-rank contractions. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverPositiveRationalTraceEntry {k : ℕ} (d : Fin 3) (i j : Fin k) : ℚ×K[k] :=
  ![(if i=j then (1/2:ℚ) else 0,.inl i),
    (if h : j < i then (1,.inr (.inr ⟨j,i,h⟩)) else (0,.inl i)),
    (if h : i < j then (1,.inr (.inl ⟨i,j,h⟩)) else (0,.inl i))] d

def crossoverPositiveRationalComponentMatch {k : ℕ} : K[k]→K[k]→ℚ
  | .inl i,.inl j => if i=j then 1 else 0
  | .inr (.inl p),.inr (.inr q) => if p=q then 1 else 0
  | .inr (.inr p),.inr (.inl q) => if p=q then 1 else 0
  | _,_ => 0

theorem crossoverPositiveTraceEntry_eq_rational {k : ℕ} (d : Fin 3) (i j : Fin k) :
    crossoverPositiveTraceEntry d i j=Prod.map (fun r : ℚ ↦ (r:ℂ)) id (crossoverPositiveRationalTraceEntry d i j) := by
  fin_cases d
  · by_cases h : i=j <;> simp [crossoverPositiveTraceEntry,crossoverPositiveRationalTraceEntry,h,Prod.map]
  · by_cases h : j < i <;> simp [crossoverPositiveTraceEntry,crossoverPositiveRationalTraceEntry,h,Prod.map]
  · by_cases h : i < j <;> simp [crossoverPositiveTraceEntry,crossoverPositiveRationalTraceEntry,h,Prod.map]

theorem crossoverFrameComplexPairMatch_eq_rational {k : ℕ} (p q : K[k]) :
    crossoverFrameComplexPairMatch p q=(crossoverPositiveRationalComponentMatch p q:ℂ) := by
  rcases p with p | (p | p) <;> rcases q with q | (q | q) <;>
    simp [crossoverFrameComplexPairMatch,crossoverPositiveRationalComponentMatch,apply_ite]

def crossoverPositiveWordPairArithmetic {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (v c : R) (a b : Fin 6) (i j h l : Fin k) : R :=
  let p := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape a) i j
  let q := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape b) h l
  algebraMap ℚ R (p.1*q.1*crossoverPositiveRationalComponentMatch p.2 q.2)*
    (if crossoverPositiveWordSite a=crossoverPositiveWordSite b then v else c)

def crossoverPositiveQuarticWordArithmetic {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (v c : R) (w : Fin 4→Fin 6) (u : Fin 4→Fin k) : R :=
  let f (i j : Fin 4) := crossoverPositiveWordPairArithmetic v c (w i) (w j)
    (u i) (u (i+1)) (u j) (u (j+1))
  f 0 1*f 2 3+f 0 2*f 1 3+f 0 3*f 1 2

theorem crossoverPositiveWordPairCovariance_eq_arithmetic {k : ℕ} (v c : ℝ)
    (a b : Fin 6) (i j h l : Fin k) :
    crossoverPositiveWordPairCovariance v c a b i j h l=
      crossoverPositiveWordPairArithmetic (v:ℂ) (c:ℂ) a b i j h l := by
  unfold crossoverPositiveWordPairCovariance
  dsimp only
  rw [crossoverPositiveTraceEntry_eq_rational,crossoverPositiveTraceEntry_eq_rational]
  let p := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape a) i j
  let q := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape b) h l
  let s := crossoverPositiveWordSite a
  let t := crossoverPositiveWordSite b
  change (p.1:ℂ)*(q.1:ℂ)*
    (((crossoverAdjacentCovarianceMatrix v c s t:ℝ):ℂ)*crossoverFrameComplexPairMatch p.2 q.2)=_
  rw [crossoverFrameComplexPairMatch_eq_rational]
  unfold crossoverPositiveWordPairArithmetic
  change _=((p.1*q.1*crossoverPositiveRationalComponentMatch p.2 q.2:ℚ):ℂ)*
    (if s=t then (v:ℂ) else (c:ℂ))
  by_cases hst : s=t
  · simp only [crossoverAdjacentCovarianceMatrix,hst,ite_true,Rat.cast_mul]
    ring
  · simp only [crossoverAdjacentCovarianceMatrix,hst,ite_false,Rat.cast_mul]
    ring

theorem crossoverPositiveQuarticWordPairing_eq_arithmetic (k : ℕ) (v c : ℝ)
    (w : Fin 4→Fin 6) (u : Fin 4→Fin k) :
    crossoverPositiveQuarticWordPairing k v c w u=
      crossoverPositiveQuarticWordArithmetic k (v:ℂ) (c:ℂ) w u := by
  unfold crossoverPositiveQuarticWordPairing crossoverPositiveQuarticWordArithmetic
  rw [crossoverGaussianComplexQuarticPairing_eq_coordinate_pairs]
  dsimp only
  simp only [crossoverGaussianComplexCoordinatePair_eq_wordCovariance,crossoverPositiveWordPairCovariance_eq_arithmetic]

end NHBandPoisson
