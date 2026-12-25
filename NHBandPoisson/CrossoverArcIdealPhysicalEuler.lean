module

public import NHBandPoisson.CrossoverArcWeightedEulerGauge
public import NHBandPoisson.CrossoverArcPhysicalCausalCoefficients

/-! The forward-cut physical ideal determinant reduces exactly to the
weighted finite Euler readout. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ
local notation "S" => J⊕J
local notation "N" => Unit⊕Unit

def crossoverArcIdealForwardPhysicalBorder (b y : J→ℝ) (g : J→ℂ) (t : ℂ) :
    Matrix (S⊕N) (S⊕N) ℂ :=
  let F := crossoverRankOnePhysicalMass b
  let u := crossoverRankOneAngularScalar y
  let h (i : J) := (Real.sqrt (F i):ℂ)
  let v := crossoverRankOnePositiveNormal F
  let z := crossoverRankOneReciprocalNormal F
  let U := t • crossoverArcForwardCausalOuter (fun i ↦ g i*h i) (fun i ↦ (h i)⁻¹)
  let V := ((3/2:ℂ)*conj t) • crossoverArcForwardCausalOuter
    (crossoverArcPhysicalCausalReciprocal b y) (fun i ↦ conj (g i)*h i*conj (u i))
  let P := crossoverPairedNormalColumns (fun i ↦ g i*(v i:ℂ)) (fun i ↦ (3/2:ℂ)*(u i*(z i:ℂ)))
  let Q := crossoverPairedNormalColumns (fun i ↦ u i*(g i*(v i:ℂ))) (fun i ↦ (z i:ℂ))
  Matrix.fromBlocks (Matrix.fromBlocks (1:M) U V (1:M)) P Qᴴ 0

set_option maxHeartbeats 4500000 in
theorem det_crossoverArcIdealForwardPhysicalBorder_eq_euler (b y : J→ℝ) (g : J→ℂ) (t : ℂ) :
    let F := crossoverRankOnePhysicalMass b
    let u := crossoverRankOneAngularScalar y
    let δ := (1/((l+1:ℕ):ℂ))
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    let p (j : ℕ) := (conj (g (Fin.ofNat (l+1) j))*g (Fin.ofNat (l+1) j))*
      ((F (Fin.ofNat (l+1) j):ℂ)*conj (u (Fin.ofNat (l+1) j)))
    let q (j : ℕ) := u (Fin.ofNat (l+1) j)/(F (Fin.ofNat (l+1) j):ℂ)
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      (crossoverArcEulerReadout r s δ p q (l+1)).det := by
  intro F u δ r s p q
  let L := ((l+1:ℕ):ℝ)
  let B := ∑ i : J,(F i)⁻¹
  let α := (Real.sqrt L)⁻¹
  let β := (Real.sqrt B)⁻¹
  let h (i : J) := (Real.sqrt (F i):ℂ)
  let k (i : J) := u i/h i
  let p₀ (i : J) := (F i:ℂ)*conj (u i)
  let q₀ (i : J) := u i/(F i:ℂ)
  let γ : ℂ := -(α:ℂ)/δ
  let ξ : ℂ := -(β:ℂ)/δ
  have hF (i : J) : 0<F i := crossoverRankOnePhysicalMass_pos b i
  have hL : 0<L := by unfold L; positivity
  have hB : 0<B := Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hF i)) Finset.univ_nonempty
  have hδ : δ≠0 := one_div_ne_zero (by exact_mod_cast (Nat.succ_ne_zero l))
  have hh (i : J) : h i≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hF i)).ne'
  have hu (i : J) : u i≠0 := by
    apply norm_ne_zero_iff.mp
    change ‖crossoverRankOneAngularScalar y i‖≠0
    rw [norm_crossoverRankOneAngularScalar]
    exact one_ne_zero
  have hk (i : J) : k i≠0 := div_ne_zero (hu i) (hh i)
  have hh₂ (i : J) : h i^2=(F i:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt (hF i).le]
  have hqk (i : J) : q₀ i/k i=(h i)⁻¹ := by
    change (u i/(F i:ℂ))/(u i/h i)=(h i)⁻¹
    rw [← hh₂ i]
    field_simp [hh i,hu i]
  have hph (i : J) : conj (g i)*p₀ i/h i=conj (g i)*h i*conj (u i) := by
    unfold p₀
    rw [← hh₂ i]
    field_simp [hh i]
  have hR : -δ*r=t := by dsimp only [r]; field_simp [hδ]
  have hS : -δ*s=(3/2:ℂ)*conj t := by dsimp only [s]; field_simp [hδ]
  have hγ : γ*(-δ)=(α:ℂ) := by dsimp only [γ]; field_simp [hδ]
  have hξ : ξ*(-δ)=(β:ℂ) := by dsimp only [ξ]; field_simp [hδ]
  have hv (i : J) : (crossoverRankOnePositiveNormal F i:ℂ)=(α:ℂ)*h i := by
    unfold crossoverRankOnePositiveNormal α h L
    rw [Real.sqrt_div (hF i).le,Complex.ofReal_div,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  have hz (i : J) : (crossoverRankOneReciprocalNormal F i:ℂ)=(β:ℂ)*(h i)⁻¹ := by
    unfold crossoverRankOneReciprocalNormal β h B
    rw [Real.sqrt_div (inv_nonneg.mpr (hF i).le),Real.sqrt_inv,Complex.ofReal_div,
      Complex.ofReal_inv,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  have hShape : crossoverArcIdealForwardPhysicalBorder b y g t=
      crossoverArcWeightedEulerGaugeBorder r s δ (α:ℂ) ((3/2:ℂ)*(β:ℂ)) γ ξ p₀ q₀ g h k := by
    unfold crossoverArcIdealForwardPhysicalBorder crossoverArcWeightedEulerGaugeBorder
    simp only [hR,hS,hqk,hph]
    congr 1
    · congr 1
      · funext i
        rw [hv]
        ring
      · funext i
        rw [hz]
        change (3/2:ℂ)*(u i*((β:ℂ)*(h i)⁻¹))=(3/2:ℂ)*(β:ℂ)*(u i/h i)
        ring
    · ext (i|i) (j|j) <;>
        simp only [crossoverPairedNormalColumns,
          Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
          Matrix.conjTranspose_apply,Matrix.of_apply,star_mul',Complex.star_def,Complex.conj_ofReal,
          Matrix.zero_apply,map_zero]
      · rw [hv j,← mul_assoc γ (-δ),hγ]
        unfold p₀
        rw [← hh₂ j]
        field_simp [hh j]
        <;> ring
      · rw [hz j,← mul_assoc ξ (-δ),hξ,mul_div_assoc,hqk]
  have hCal : α*((3/2:ℝ)*β)*(-α/L⁻¹)*(-β/L⁻¹)=
      (3/2:ℝ)/crossoverRankOnePhysicalReciprocalJacobian b := by
    calc
      _=(3/2:ℝ)*(α^2*β^2)/(L⁻¹)^2 := by ring
      _=_ := by
        unfold α β crossoverRankOnePhysicalReciprocalJacobian
        rw [inv_pow,inv_pow,inv_pow,Real.sq_sqrt hL.le,Real.sq_sqrt hB.le]
        change (3/2:ℝ)*(L⁻¹*B⁻¹)/(L^2)⁻¹=(3/2:ℝ)/(B/L)
        field_simp [hL.ne',hB.ne']
  have hScale : (α:ℂ)*((3/2:ℂ)*(β:ℂ))*γ*ξ=
      (3/2:ℂ)/(crossoverRankOnePhysicalReciprocalJacobian b:ℂ) := by
    have hδr : δ=((L⁻¹:ℝ):ℂ) := by simp [δ,L,one_div]
    simpa only [γ,ξ,hδr,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hCal
  rw [hShape,det_crossoverArcWeightedEulerGaugeBorder _ _ _ _ _ _ _ _ _ _ _ _ hh hk,hScale]
  have hJ : (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr ((div_pos hB hL).ne')
  have hCancel (z : ℂ) : (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      ((3/2:ℂ)/(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*z)/(3/2:ℂ)=z := by
    field_simp [hJ]
  rw [hCancel]
  let pN (j : ℕ) := p₀ (Fin.ofNat (l+1) j)
  let qN (j : ℕ) := q₀ (Fin.ofNat (l+1) j)
  let gN (j : ℕ) := g (Fin.ofNat (l+1) j)
  have hzN (i : J) : Fin.ofNat (l+1) i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h := det_crossoverArcWeightedEulerCausalBorder_eq_site (l:=l) r s δ pN qN gN
  simp only [pN,qN,gN,hzN] at h
  rw [← h,det_crossoverArcWeightedEulerCausalBorder_eq,det_crossoverArcEulerCausalBorder]

end NHBandPoisson
