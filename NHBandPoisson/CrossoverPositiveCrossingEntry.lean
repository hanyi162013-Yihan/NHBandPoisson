module

public import NHBandPoisson.CrossoverPositiveTracePairArithmetic

/-! The two pairings in the cubic Wick contraction use explicit
rational weights for the diagonal and oriented shear entries. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

local notation "K[" k "]" => GinibreHermitianComponent k

def crossoverConjugateComponent {k : ℕ} : K[k]→K[k]
  | .inl p => .inl p
  | .inr (.inl p) => .inr (.inr p)
  | .inr (.inr p) => .inr (.inl p)

theorem crossoverOrientedComponentRealLabel_conjugate {k : ℕ} (p : K[k]) (b : Fin 2) :
    crossoverOrientedComponentRealLabel (crossoverConjugateComponent p) b=
      crossoverOrientedComponentRealLabel p b := by
  rcases p with p | (p | p) <;> rfl

theorem crossoverOrientedComponentRealWeight_conjugate {k : ℕ} (p : K[k]) (b : Fin 2) :
    crossoverOrientedComponentRealWeight (crossoverConjugateComponent p) b=
      conj (crossoverOrientedComponentRealWeight p b) := by
  rcases p with p | (p | p) <;> fin_cases b <;>
    simp [crossoverConjugateComponent,crossoverOrientedComponentRealWeight,map_div₀,map_mul,map_ofNat]

def crossoverPositiveCrossingEntryRational {k : ℕ} (conjugate : Bool)
    (a b : Fin 6) (i j h l : Fin k) : ℚ :=
  let p := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape a) i j
  let q := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape b) h l
  p.1*q.1*crossoverPositiveRationalComponentMatch p.2
    (if conjugate then crossoverConjugateComponent q.2 else q.2)

theorem sum_crossoverPositiveCrossingEntry_eq_rational {k : ℕ} (conjugate : Bool)
    (a b : Fin 6) (i j h l : Fin k) :
    (∑ t : Fin 2×Fin 2,
      if (crossoverPositiveWordEntryIndex a i j t.1).2=(crossoverPositiveWordEntryIndex b h l t.2).2 then
        crossoverPositiveWordEntryWeight a i j t.1*
          (if conjugate then conj (crossoverPositiveWordEntryWeight b h l t.2)
            else crossoverPositiveWordEntryWeight b h l t.2) else 0)=
        (crossoverPositiveCrossingEntryRational conjugate a b i j h l:ℂ) := by
  let p := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape a) i j
  let q := crossoverPositiveRationalTraceEntry (crossoverPositiveWordShape b) h l
  let w := if conjugate then crossoverConjugateComponent q.2 else q.2
  have hL (t : Fin 2) : crossoverOrientedComponentRealLabel w t=
      crossoverOrientedComponentRealLabel q.2 t := by
    cases conjugate <;> simp [w,crossoverOrientedComponentRealLabel_conjugate]
  have hW (t : Fin 2) :
      (if conjugate then conj ((q.1:ℂ)*crossoverOrientedComponentRealWeight q.2 t)
        else (q.1:ℂ)*crossoverOrientedComponentRealWeight q.2 t)=
        (q.1:ℂ)*crossoverOrientedComponentRealWeight w t := by
    cases conjugate <;> simp [w,crossoverOrientedComponentRealWeight_conjugate,map_mul]
  have hEntry (t : Fin 2×Fin 2) :
      (if (crossoverPositiveWordEntryIndex a i j t.1).2=(crossoverPositiveWordEntryIndex b h l t.2).2 then
        crossoverPositiveWordEntryWeight a i j t.1*
          (if conjugate then conj (crossoverPositiveWordEntryWeight b h l t.2)
            else crossoverPositiveWordEntryWeight b h l t.2) else 0)=
      ((p.1:ℂ)*(q.1:ℂ))*(crossoverOrientedComponentRealWeight p.2 t.1*
        crossoverOrientedComponentRealWeight w t.2*
        (if crossoverOrientedComponentRealLabel p.2 t.1=crossoverOrientedComponentRealLabel w t.2
          then 1 else 0)) := by
    unfold crossoverPositiveWordEntryIndex crossoverPositiveWordEntryWeight
    simp only [crossoverPositiveTraceEntry_eq_rational,Prod.map_fst,Prod.map_snd,id_eq]
    change (if crossoverOrientedComponentRealLabel p.2 t.1=crossoverOrientedComponentRealLabel q.2 t.2 then
      ((p.1:ℂ)*crossoverOrientedComponentRealWeight p.2 t.1)*
        (if conjugate then conj ((q.1:ℂ)*crossoverOrientedComponentRealWeight q.2 t.2)
          else (q.1:ℂ)*crossoverOrientedComponentRealWeight q.2 t.2) else 0)=_
    rw [hW,hL]
    split_ifs <;> simp only [mul_zero,mul_one] <;> ring
  simp only [hEntry,← Finset.mul_sum,Fintype.sum_prod_type]
  rw [crossoverOriented_real_covariance_match,crossoverFrameComplexPairMatch_eq_rational]
  simp only [crossoverPositiveCrossingEntryRational,Rat.cast_mul]
  rfl

end NHBandPoisson
