module

public import NHBandPoisson.CrossoverFlatOrderedResponse

/-! Two oppositely oriented physical cut blocks have a common
dimension-independent flat-inverse estimate on the spatial mesh. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
local notation "J" => Fin (l+1)
local notation "P" => Matrix I I ℂ
local notation "N" => (J⊕J)×I
local notation "A" => Matrix N N ℂ

def crossoverFlatOrderedKernel (U V : J→J→P) : A :=
  fun p q ↦ match p.1,q.1 with
    | Sum.inl i,Sum.inr j => if j < i then U i j p.2 q.2 else 0
    | Sum.inr i,Sum.inl j => if i < j then V i j p.2 q.2 else 0
    | _,_ => 0

private def crossoverFlatOrderedKernelField (a : ℂ) (U V : J→J→P) : A :=
  crossoverFlatOrderedKernel
    (fun i j ↦ crossoverFlatResponseScalar a true true • U i j)
    (fun i j ↦ crossoverFlatResponseScalar a false false • V i j)

omit [DecidableEq I] in
private theorem ginibreComplexFrobeniusSq_siteEdge_blocks (R : A) :
    ginibreComplexFrobeniusSq R =
      ∑ s : Bool, ∑ t : Bool, ∑ α : I, ∑ β : I,
        ginibreComplexFrobeniusSq (fun i j : J ↦ R (ginibreSiteEdgeLabel s i,α)
          (ginibreSiteEdgeLabel t j,β)) := by
  unfold ginibreComplexFrobeniusSq
  simp only [Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_sum_type,ginibreSiteEdgeLabel,
    Finset.sum_add_distrib]
  -- Move the internal labels past the spatial labels in each of the four summands.
  have h (f : J→I→J→I→ℝ) :
      (∑ j,∑ β,∑ i,∑ α,f j β i α)=(∑ α,∑ β,∑ j,∑ i,f j β i α) := by
    calc
      _ = (∑ β,∑ j,∑ i,∑ α,f j β i α) := Finset.sum_comm
      _ = (∑ β,∑ j,∑ α,∑ i,f j β i α) :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = (∑ β,∑ α,∑ j,∑ i,f j β i α) :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [h,h,h,h]
  ac_rfl

private theorem crossoverFlatOrderedBlock_response_apply
    (a : ℂ) (U V : J→J→P) (s t : Bool) (i j : J) (α β : I) :
    let W := if t then V else U
    let H := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:P)
    let R := H*crossoverFlatOrderedKernel U V-crossoverFlatOrderedKernelField a U V
    let K := crossoverOrderedMatrix t (fun i j ↦ W i j α β)
    R (ginibreSiteEdgeLabel s i,α) (ginibreSiteEdgeLabel t j,β)=
      (crossoverFlatResponse a s (!t)*K-crossoverFlatResponseScalar a s (!t) • K : Matrix J J ℂ) i j := by
  intro W H R K
  cases s <;> cases t <;>
    simp [R,H,K,W,crossoverFlatOrderedKernelField,crossoverFlatOrderedKernel,crossoverOrderedMatrix,
      crossoverFlatResponse,crossoverFlatResponseScalar,ginibreSiteEdgeLabel,Matrix.sub_apply,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.kronecker_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.mul_sum,ite_mul,mul_ite,mul_assoc]

set_option maxHeartbeats 3200000 in
theorem exists_crossoverFlatOrderedBlockResponse_error_sq_le {δ : ℝ} (hδ : 0<δ) :
    ∃ K q : ℝ, 0<K ∧ 0<q ∧ q<1 ∧
      ∀ {l : ℕ}, 3≤l+1 → ∀ (a : ℂ), δ≤1-‖a‖^2 →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (U V : Fin (l+1)→Fin (l+1)→Matrix I I ℂ) (m : ℕ) {B ε : ℝ}, 0≤B → 0≤ε →
      (∀ i j α β, ‖U i j α β‖≤B ∧ ‖V i j α β‖≤B) →
      (∀ i j k α β, openBlockDistance i k≤m →
        ‖U k j α β-U i j α β‖≤ε ∧ ‖V k j α β-V i j α β‖≤ε) →
      let H := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹ ⊗ₖ (1:Matrix I I ℂ)
      let E := crossoverFlatOrderedKernel U V
      let E₀ := crossoverFlatOrderedKernel
        (fun i j ↦ (((1-‖a‖^2:ℝ):ℂ)⁻¹) • U i j)
        (fun i j ↦ (3/2:ℂ) • V i j)
      ginibreComplexFrobeniusSq (H*E-E₀)/(l+1:ℝ)^2≤
        (4*(Fintype.card I:ℝ)^2)*
          ((K*ε+2*B*(K*q^m))^2+(2*B*K)^2*(2*(2*(m:ℝ)+1)/(l+1:ℝ))) := by
  obtain ⟨K,q,hK,hq,hq₁,h⟩ := exists_crossoverFlatResponse_orderedLocalContraction hδ
  refine ⟨K,q,hK,hq,hq₁,?_⟩
  intro l hL a ha I _ _ U V m B ε hB hε hBound hSlow H E E₀
  let L₀ := (l+1:ℝ)^2
  let error := (K*ε+2*B*(K*q^m))^2+(2*B*K)^2*(2*(2*(m:ℝ)+1)/(l+1:ℝ))
  have hL₀ : 0<L₀ := sq_pos_of_pos (by positivity)
  have hE₀ : E₀=crossoverFlatOrderedKernelField a U V := by
    simp only [E₀,crossoverFlatOrderedKernelField,crossoverFlatResponseScalar,Bool.false_eq_true,
      ite_true,ite_false]
  let S : Matrix ((Fin (l+1)⊕Fin (l+1))×I) ((Fin (l+1)⊕Fin (l+1))×I) ℂ := H*E-E₀
  have hEach (s t : Bool) (α β : I) :
      ginibreComplexFrobeniusSq (fun i j : Fin (l+1) ↦
        S (ginibreSiteEdgeLabel s i,α) (ginibreSiteEdgeLabel t j,β))≤ error*L₀ := by
    let Z (i j : Fin (l+1)) : ℂ := (if t then V else U) i j α β
    let R : Matrix (Fin (l+1)) (Fin (l+1)) ℂ :=
      crossoverFlatResponse a s (!t)*crossoverOrderedMatrix t Z-
        crossoverFlatResponseScalar a s (!t) • crossoverOrderedMatrix t Z
    rw [show (fun i j : Fin (l+1) ↦ S
        (ginibreSiteEdgeLabel s i,α) (ginibreSiteEdgeLabel t j,β))=R by
      funext i j
      have hEq := crossoverFlatOrderedBlock_response_apply a U V s t i j α β
      show S _ _= R i j
      dsimp only [S]
      rw [hE₀]
      exact hEq]
    have hZ : ∀ i j, ‖Z i j‖≤B := by
      intro i j
      cases t
      · exact (hBound i j α β).1
      · exact (hBound i j α β).2
    have hZ' : ∀ i j k, openBlockDistance i k≤m → ‖Z k j-Z i j‖≤ε := by
      intro i j k hk
      cases t
      · exact (hSlow i j k α β hk).1
      · exact (hSlow i j k α β hk).2
    exact (div_le_iff₀ hL₀).mp (h hL a ha s (!t) t Z m hB hε hZ hZ')
  apply (div_le_iff₀ hL₀).mpr
  change ginibreComplexFrobeniusSq S≤(4*(Fintype.card I:ℝ)^2)*error*L₀
  rw [ginibreComplexFrobeniusSq_siteEdge_blocks]
  calc
    _ ≤ ∑ _s : Bool,∑ _t : Bool,∑ _α : I,∑ _β : I,error*L₀ :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦
        Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ hEach s t α β
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      change _=4*(Fintype.card I:ℝ)^2*error*L₀
      ring

end NHBandPoisson
