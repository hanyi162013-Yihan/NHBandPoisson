module

public import NHBandPoisson.CrossoverSourcePositiveDefectActualAction
public import NHBandPoisson.CrossoverSourcePositiveDefectCutDominance
public import NHBandPoisson.CrossoverSourcePositiveDefectCutQuartic

/-! The translated positive action on each collar sector dominates the
pinned retained quadratic, its exact clipped remainder, the deleted
one-site penalties, and a strictly positive cost per collar site. -/

@[expose] public noncomputable section

open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "U[" k "," l "]" => (GinibreHermitianComponent k → RingIncrements (l+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)
local notation "Qloss[" k "]" => (12*(48*(k+1:ℝ))^2*8^4)

set_option maxHeartbeats 18000000 in
theorem exists_crossoverSourcePositive_shifted_sector_action_le_of_det (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ c r : ℝ, 0<c ∧ c≤1 ∧ 0<r ∧ ∀ ε > 0, ε≤r →
      ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      ∀ (l : ℕ) (u : U[k+1,l]) (a : ℂ) (C : M[k+1]), C.trace=0 →
      ‖a‖^2≤1-δ →
      ∀ B : ℝ, 0≤B → (∃ q' : ℝ, 0≤q' ∧ ‖(a • (1:M[k+1])+C).det‖^2=q'^Fintype.card (Fin (k+1)) ∧ |q'-‖a‖^2|≤16*B^2) → 16*B^2≤δ/2 →
      let e := finRotate (l+1)
      let f := ginibreFrameClosedTangentField u
      let D := Finset.univ.filter fun i ↦ ρ<‖f i‖
      let L := Finset.univ.filter fun i ↦ crossoverSourcePositiveDefectTaper e D m i<1
      let E := insert (Fin.last l) L
      let z := crossoverPositiveDefectCoordinates E f
      let q := ‖a‖^2
      let A := crossoverPositiveDefectPrecision k q c E
      let F := ginibreAdjacentSumOn (crossoverPositiveRegularEdges E) e
        (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
      (∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (f i) p|≤ε) ∧ D⊆L ∧
      (z ⬝ᵥ A *ᵥ z)+F (toLp 2 z)-Qloss[k]*(Fintype.card K[k]:ℝ)*
        crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 z)+
        (δ/32)*(∑ i ∈ L.erase (Fin.last l),crossoverPositiveDefectSiteCost (f i))+
        θ*ginibreRingPhysicalSchurCost u C+b*L.card-
        16*B^2*((l+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)) ≤
        (∑ i, ginibreFramePairAction q (f i,f (e.symm i)))+
          (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1) := by
  let γ := δ/32
  have hγ : 0<γ := by unfold γ; positivity
  have hQ : 0≤Qloss[k] := by positivity
  obtain ⟨c,r,hc,hc₁,hr,hChart⟩ := exists_crossoverSourcePositiveDefectChart_quartic_le k hγ hQ
  refine ⟨c,r,hc,hc₁,hr,?_⟩
  intro ε hε hCut
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,hAct⟩ := exists_crossoverSourcePositive_actual_tapered_action_le_of_det k hδ hε
  let a₀ := ((2*m+5:ℕ):ℝ)
  have ha₀ : 0<a₀ := by unfold a₀; exact_mod_cast (show 0<2*m+5 by omega)
  refine ⟨ρ,m,θ,b/a₀,hρ,hm,hθ,div_pos hb ha₀,?_⟩
  intro l u a C hC hBulk B hB hSpec hSmall e f D L E z q A F
  let w := crossoverSourcePositiveDefectTaper e D m
  let P (i : Fin (l+1)) := crossoverPositiveDefectSiteCost (f i)
  have hD : D⊆L := by
    intro i hi
    have hw := crossoverSourcePositiveDefectTaper_mem_Icc e D hm i
    have hw₀ : w i=0 := le_antisymm
      (le_of_not_gt (fun h ↦ notMem_of_crossoverSourcePositiveDefectTaper_positive e D m i (.inl h) hi)) hw.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change w i<1
    exact hw₀ ▸ zero_lt_one
  have hDE : D⊆E := hD.trans (Finset.subset_insert _ _)
  have hCover (i : Fin (l+1)) (hi : i∉E) : w i=1 := by
    apply le_antisymm (crossoverSourcePositiveDefectTaper_mem_Icc e D hm i).2
    by_contra! h
    exact hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hGood,hMain⟩ := hAct l u a C hC hBulk B hB hSpec hSmall
  refine ⟨hGood,hD,?_⟩
  have hSmallChart (i : Fin (l+1)) (hi : i∉D) := hChart (f i) (fun p ↦ (hGood i hi p).trans hCut)
  have hClip (i : Fin (l+1)) (hi : i∉E) (p : K[k]) := hGood i (fun h ↦ hi (hDE h)) p
  let d (i : Fin (l+1)) := if i∈L.erase (Fin.last l) then (δ/64)*P i else 0
  have hD₀ (i : Fin (l+1)) : d i≤((δ/16)/4)*P i := by
    unfold d
    split_ifs
    · exact le_of_eq (by ring)
    · exact mul_nonneg (by positivity) (crossoverPositiveDefectSiteCost_nonneg _)
  have hQuad (i : Fin (l+1)) (hi : i∉E) :
      (c/2)*(∑ p, (ginibreHermitianTangentComponent (f i) p)^2)≤((δ/16)/4)*P i :=
    ((hSmallChart i (fun h ↦ hi (hDE h))).1).trans (mul_le_mul_of_nonneg_right
      (by unfold γ; linarith only [hδ]) (crossoverPositiveDefectSiteCost_nonneg _))
  have hSector := crossoverPositiveDefectSectorAction_le_cutAction f E d (q := q) hClip hQuad (fun i _ ↦ hD₀ i)
  have hPenalty : 2*∑ i ∈ E, d i = (δ/32)*∑ i ∈ L.erase (Fin.last l),P i := by
    have hSub : L.erase (Fin.last l)⊆E := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
    unfold d
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr hSub,← Finset.mul_sum]
    ring
  dsimp only at hSector
  rw [hPenalty] at hSector
  have hCost := crossoverSourcePositive_cutAction_with_reserve_le u E w (sq_nonneg ‖a‖) hδ.le hBulk hCover
  have hQuartic := sum_crossoverSourcePositive_cut_quartic_charge_le f D E hDE hQ hγ.le
    (fun i hi ↦ (hSmallChart i hi).2)
  have hRetained := mul_le_mul_of_nonneg_left (sum_crossoverSourcePositive_regular_quartic_le f E hε.le hClip) hQ
  have hCard : (L.card:ℝ)≤a₀*D.card := by
    unfold L a₀
    exact_mod_cast (card_crossoverSourcePositiveDefectTaper_lt_one e D hm)
  have hB' : (b/a₀)*L.card≤b*D.card := by
    refine (mul_le_mul_of_nonneg_left hCard (div_nonneg hb.le ha₀.le)).trans_eq ?_
    field_simp
  let Q := crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 z)
  change (z ⬝ᵥ A *ᵥ z)+F (toLp 2 z)+(δ/32)*∑ i ∈ L.erase (Fin.last l),P i ≤ _ at hSector
  change Qloss[k]*(∑ i ∈ Dᶜ, (ginibreFrameCoordinateSize (f i))^4) ≤
    Qloss[k]*(∑ i ∈ Eᶜ, (ginibreFrameCoordinateSize (f i))^4)+(δ/32)*(∑ i ∈ E,P i) at hQuartic
  change Qloss[k]*(∑ i ∈ Eᶜ, (ginibreFrameCoordinateSize (f i))^4)≤Qloss[k]*((Fintype.card K[k]:ℝ)*Q) at hRetained
  dsimp only at hCost hMain
  change (∑ i, crossoverPositiveDefectCutAction E q (δ/16) f i)+(δ/32)*(∑ i ∈ E,P i) ≤ _ at hCost
  linarith only [hMain,hCost,hSector,hQuartic,hRetained,hB']

theorem exists_crossoverSourcePositive_shifted_sector_action_le (k : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ c r : ℝ, 0<c ∧ c≤1 ∧ 0<r ∧ ∀ ε > 0, ε≤r →
      ∃ (ρ : ℝ) (m : ℕ) (θ b : ℝ), 0<ρ ∧ 0<m ∧ 0<θ ∧ 0<b ∧
      ∀ (l : ℕ) (u : U[k+1,l]) (a : ℂ) (C : M[k+1]), C.trace=0 →
      (a • (1:M[k+1])+C).IsUpperTriangular → ‖a‖^2≤1-δ →
      ∀ B : ℝ, 0≤B → (∀ i, ‖C i i‖≤B) → 16*B^2≤δ/2 →
      let e := finRotate (l+1)
      let f := ginibreFrameClosedTangentField u
      let D := Finset.univ.filter fun i ↦ ρ<‖f i‖
      let L := Finset.univ.filter fun i ↦ crossoverSourcePositiveDefectTaper e D m i<1
      let E := insert (Fin.last l) L
      let z := crossoverPositiveDefectCoordinates E f
      let q := ‖a‖^2
      let A := crossoverPositiveDefectPrecision k q c E
      let F := ginibreAdjacentSumOn (crossoverPositiveRegularEdges E) e
        (crossoverPositivePairCoordinateRemainder (k := k) q ∘ ginibreEuclideanClip ε)
      (∀ i ∉ D, ∀ p, |ginibreHermitianTangentComponent (f i) p|≤ε) ∧ D⊆L ∧
      (z ⬝ᵥ A *ᵥ z)+F (toLp 2 z)-Qloss[k]*(Fintype.card K[k]:ℝ)*
        crossoverSourcePositiveDefectClippedQuartic ε (toLp 2 z)+
        (δ/32)*(∑ i ∈ L.erase (Fin.last l),crossoverPositiveDefectSiteCost (f i))+
        θ*ginibreRingPhysicalSchurCost u C+b*L.card-
        16*B^2*((l+1:ℝ)*(k+1:ℝ)*(2+2*ε/3)) ≤
        (∑ i, ginibreFramePairAction q (f i,f (e.symm i)))+
          (ginibreRingPhysicalSchurCost u (a • (1:M[k+1])+C)-q*ginibreRingPhysicalSchurCost u 1) := by
  obtain ⟨c,r,hc,hc₁,hr,h⟩ := exists_crossoverSourcePositive_shifted_sector_action_le_of_det k hδ
  refine ⟨c,r,hc,hc₁,hr,?_⟩
  intro ε hε hCut
  obtain ⟨ρ,m,θ,b,hρ,hm,hθ,hb,ha⟩ := h ε hε hCut
  refine ⟨ρ,m,θ,b,hρ,hm,hθ,hb,?_⟩
  intro l u a C hC hTri hBulk B hB hDiag hSmall
  exact ha l u a C hC hBulk B hB (exists_crossoverSourcePositiveDeterminantalCenter_of_triangular a C hC hTri hB hDiag) hSmall

end NHBandPoisson
