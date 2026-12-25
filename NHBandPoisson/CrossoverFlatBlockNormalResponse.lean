module

public import NHBandPoisson.CrossoverFlatNormalResponse
public import NHBandPoisson.GinibreRingFrameModeReadout

/-! The flat inverse applied to paired normal fields has a
length-independent rectangular Hilbert–Schmidt error. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
local notation "J" => Fin (l+1)
local notation "H" => Matrix P P ℂ
local notation "I" => (J⊕J)×P
local notation "N" => P⊕P
local notation "A" => Matrix I N ℂ

def crossoverFlatPairedNormal (U V : J→H) : A :=
  fun i j ↦ match i.1,j with
    | .inl s,.inl p => U s i.2 p
    | .inr s,.inr p => V s i.2 p
    | _,_ => 0

private def crossoverFlatPairedNormalLabel (t : Bool) (p : P) : N :=
  if t then Sum.inl p else Sum.inr p

private theorem crossoverFlatPairedNormal_response_apply
    (a : ℂ) (U V : J→H) (s t : Bool) (i : J) (p q : P) :
    let H₀ := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:H)
    let W : J→ℂ := fun j ↦ (if t then U else V) j p q
    (H₀*crossoverFlatPairedNormal U V : A) (ginibreSiteEdgeLabel s i,p)
      (crossoverFlatPairedNormalLabel t q)=(crossoverFlatResponse a s t *ᵥ W) i := by
  intro H₀ W
  cases s <;> cases t <;>
    simp [H₀,W,crossoverFlatPairedNormal,crossoverFlatPairedNormalLabel,ginibreSiteEdgeLabel,
      crossoverFlatResponse,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,mul_ite,ite_mul]

private theorem crossoverFlatPairedNormal_zeroMode_apply
    (a : ℂ) (U V : J→H) (s t : Bool) (i : J) (p q : P) :
    let W : J→ℂ := fun j ↦ (if t then U else V) j p q
    crossoverFlatPairedNormal
      (fun j ↦ crossoverFlatResponseScalar a true true • U j)
      (fun j ↦ crossoverFlatResponseScalar a false false • V j)
      (ginibreSiteEdgeLabel s i,p) (crossoverFlatPairedNormalLabel t q)=
      crossoverFlatResponseScalar a s t*W i := by
  intro W
  cases s <;> cases t <;>
    simp [crossoverFlatPairedNormal,crossoverFlatPairedNormalLabel,ginibreSiteEdgeLabel,
      crossoverFlatResponseScalar,W,Matrix.smul_apply,smul_eq_mul]

set_option maxHeartbeats 2100000 in
theorem exists_crossoverFlatPairedNormal_error_sq_le {δ : ℝ} (hδ : 0<δ) :
    ∃ K ρ : ℝ,0<K ∧ 0<ρ ∧ ρ<1 ∧ ∀ {l : ℕ},3≤l+1 →
      ∀ (a : ℂ),δ≤1-‖a‖^2 →
      ∀ {P : Type*} [Fintype P] [DecidableEq P],
      ∀ (U V : Fin (l+1)→Matrix P P ℂ) (m : ℕ) {B ε : ℝ},0≤B → 0≤ε →
      (∀ i p q,‖U i p q‖≤B ∧ ‖V i p q‖≤B) →
      (∀ i j p q,cyclicBlockDistance i j≤m →
        ‖U j p q-U i p q‖≤ε ∧ ‖V j p q-V i p q‖≤ε) →
      let H₀ := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:Matrix P P ℂ)
      let C := crossoverFlatPairedNormal U V
      let C₀ := crossoverFlatPairedNormal
        (fun j ↦ (((1-‖a‖^2:ℝ):ℂ)⁻¹) • U j) (fun j ↦ (3/2:ℂ) • V j)
      let E := ginibreRingFrameNormalScale l • (H₀*C-C₀)
      (∑ j,∑ i,‖E i j‖^2)≤4*(Fintype.card P:ℝ)^2*(K*(ε+2*B*ρ^m))^2 := by
  obtain ⟨K,ρ,hK,hρ,hρ₁,HK⟩ := exists_crossoverFlatResponse_normalLocalContraction hδ
  refine ⟨K,ρ,hK,hρ,hρ₁,?_⟩
  intro l hL a ha P _ _ U V m B ε hB hε hb hs H₀ C C₀ E
  have hAll (s t : Bool) (i : Fin (l+1)) (p q : P) :
      ‖(H₀*C-C₀) (ginibreSiteEdgeLabel s i,p) (crossoverFlatPairedNormalLabel t q)‖≤
        K*(ε+2*B*ρ^m) := by
    rw [Matrix.sub_apply,crossoverFlatPairedNormal_response_apply]
    rw [show C₀ (ginibreSiteEdgeLabel s i,p) (crossoverFlatPairedNormalLabel t q)=_ from
      crossoverFlatPairedNormal_zeroMode_apply a U V s t i p q]
    apply HK hL a ha s t (fun j ↦ (if t then U else V) j p q) m hB hε
    · intro j
      cases t
      · exact (hb j p q).2
      · exact (hb j p q).1
    · intro j j' hj
      cases t
      · exact (hs j j' p q hj).2
      · exact (hs j j' p q hj).1
  have hScale : ‖ginibreRingFrameNormalScale l‖^2=(1/(l+1):ℝ) := by
    have hL₀ : 0<(l:ℝ)+1 := by positivity
    simp only [ginibreRingFrameNormalScale,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt hL₀.le,Nat.cast_succ,one_div]
  have hEntry (i : (Fin (l+1)⊕Fin (l+1))×P) (j : P⊕P) :
      ‖E i j‖^2 ≤ (1/(l+1):ℝ)*(K*(ε+2*B*ρ^m))^2 := by
    rcases i with ⟨i,p⟩
    dsimp only [E]
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,hScale]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rcases i with i|i <;> rcases j with q|q
    · exact hAll true true i p q
    · exact hAll true false i p q
    · exact hAll false true i p q
    · exact hAll false false i p q
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hEntry i j).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  field_simp
  <;> ring

end NHBandPoisson
