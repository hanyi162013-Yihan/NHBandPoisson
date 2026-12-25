module

public import NHBandPoisson.CrossoverPathTranslation
public import NHBandPoisson.SchurFlagRingOrdinaryFactors

/-! The scalar spatial potential in Proposition 19.1 cancels exactly
from the regular entries of the pinned source. The proof acts on
each row separately. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {k : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "W" => Matrix (Fin k×Fin k) (Fin k×Fin k) ℂ

def crossoverPinnedSourceEntry (P : I → I → ℂ) (F : I → M) (D B : M)
    (v : I → ℂ) (i e : I) : W :=
  let Dᵢ := D-v i • (1:M)
  let Bᵢ := B-v i • (1:M)
  let S := ∑ j, P i j • F j
  (if e < i then (1:M) ⊗ₖ Dᵢ else 0)-
    ∑ j, P i j • (if e < j then (Bᵢ*S⁻¹*F j) ⊗ₖ (1:M) else 0)

theorem crossoverPinnedSourceEntry_eq_of_constant_cut (P : I → I → ℂ) (F : I → M)
    (D B : M) (v : I → ℂ) (i e : I)
    (hS : IsUnit (∑ j, P i j • F j : M).det)
    (hCut : ∀ j, P i j≠0 → (e < j ↔ e < i)) :
    crossoverPinnedSourceEntry P F D B v i e=if e < i then crossoverTensorSource D B else 0 := by
  let Dᵢ := D-v i • (1:M)
  let Bᵢ := B-v i • (1:M)
  let S := ∑ j, P i j • F j
  have hTerms :
      (∑ j, P i j • (if e < j then (Bᵢ*S⁻¹*F j) ⊗ₖ (1:M) else 0))=
        ∑ j, P i j • (if e < i then (Bᵢ*S⁻¹*F j) ⊗ₖ (1:M) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P i j=0
    · simp only [hj,zero_smul]
    · by_cases hi : e < i
      · simp only [ite_eq_left hi,ite_eq_left ((hCut j hj).mpr hi)]
      · simp only [ite_eq_right hi,ite_eq_right (fun h ↦ hi ((hCut j hj).mp h))]
  have hSum :
      (∑ j, P i j • ((Bᵢ*S⁻¹*F j) ⊗ₖ (1:M)))=Bᵢ ⊗ₖ (1:M) := by
    calc
      _ = (∑ j, P i j • (Bᵢ*S⁻¹*F j)) ⊗ₖ (1:M) := by
        ext a b
        simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
      _ = (Bᵢ*S⁻¹*S) ⊗ₖ (1:M) := by
        unfold S
        rw [Matrix.mul_sum]
        simp only [Matrix.mul_smul]
      _ = _ := by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hS,Matrix.mul_one]
  change (if e < i then (1:M) ⊗ₖ Dᵢ else 0)-
    (∑ j, P i j • (if e < j then (Bᵢ*S⁻¹*F j) ⊗ₖ (1:M) else 0))=_
  rw [hTerms]
  by_cases h : e < i
  · simp only [ite_eq_left h,hSum]
    change crossoverTensorSource Dᵢ Bᵢ=crossoverTensorSource D B
    simpa only [Dᵢ,Bᵢ,neg_smul,sub_eq_add_neg] using crossoverTensorSource_translate D B (-v i)
  · simp only [ite_eq_right h,smul_zero,Finset.sum_const_zero,sub_zero]

theorem crossoverPinnedSourceEntry_potential_difference_zero_of_constant_cut
    (P : I → I → ℂ) (F : I → M) (D B : M) (v : I → ℂ) (i e : I)
    (hS : IsUnit (∑ j, P i j • F j : M).det)
    (hCut : ∀ j, P i j≠0 → (e < j ↔ e < i)) :
    crossoverPinnedSourceEntry P F D B v i e=crossoverPinnedSourceEntry P F D B 0 i e := by
  rw [crossoverPinnedSourceEntry_eq_of_constant_cut _ _ _ _ _ _ _ hS hCut,
    crossoverPinnedSourceEntry_eq_of_constant_cut _ _ _ _ _ _ _ hS hCut]

/-- Potential-dependent entries can only occur at the wrap rows
or at the two cuts bordering an interior row. -/
def crossoverSourceExceptionalCuts (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun (i,e) ↦ (i:ℕ)=0 ∨ (i:ℕ)+1=L ∨ e=i ∨ (e:ℕ)+1=i)

theorem card_crossoverSourceExceptionalCuts_le (L : ℕ) :
    (crossoverSourceExceptionalCuts L).card≤4*L := by
  cases L with
  | zero => simp [crossoverSourceExceptionalCuts]
  | succ n =>
    let a : Finset (Fin (n+1) × Fin (n+1)) := Finset.univ.image (fun e ↦ (0,e))
    let b : Finset (Fin (n+1) × Fin (n+1)) := Finset.univ.image (fun e ↦ (Fin.last n,e))
    let c : Finset (Fin (n+1) × Fin (n+1)) := Finset.univ.image (fun e ↦ (e,e))
    let d : Finset (Fin (n+1) × Fin (n+1)) := Finset.univ.image
      (fun e : Fin (n+1) ↦ (⟨min ((e:ℕ)+1) n,by omega⟩,e))
    have hSub : crossoverSourceExceptionalCuts (n+1) ⊆ a∪b∪c∪d := by
      rintro ⟨i,e⟩ h
      simp only [crossoverSourceExceptionalCuts,Finset.mem_filter,Finset.mem_univ,true_and] at h
      rcases h with hi | hi | he | hi
      · have hi₀ : i=0 := Fin.ext hi
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by rw [hi₀]⟩)))
      · have hi₁ : i=Fin.last n := Fin.ext (by simpa using (show (i:ℕ)=n by omega))
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by rw [hi₁]⟩)))
      · subst e
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      · have hle : (e:ℕ)+1≤n := by have := i.isLt; omega
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e,Finset.mem_univ _,Prod.ext (Fin.ext (by simp only [min_eq_left hle]; omega)) rfl⟩)
    have ha : a.card≤n+1 := Finset.card_image_le.trans_eq (by simp)
    have hb : b.card≤n+1 := Finset.card_image_le.trans_eq (by simp)
    have hc : c.card≤n+1 := Finset.card_image_le.trans_eq (by simp)
    have hd : d.card≤n+1 := Finset.card_image_le.trans_eq (by simp)
    have hab := Finset.card_union_le a b
    have habc := Finset.card_union_le (a∪b) c
    have habcd := Finset.card_union_le (a∪b∪c) d
    have hle := Finset.card_le_card hSub
    omega

theorem crossoverPinnedSourceEntry_potential_difference_zero_off_exceptionalCuts
    {L : ℕ} (P : Fin L → Fin L → ℂ) (F : Fin L → M) (D B : M) (v : Fin L → ℂ)
    (i e : Fin L) (hS : IsUnit (∑ j, P i j • F j : M).det)
    (hSupport : ∀ j, P i j≠0 → (i:ℕ)≤(j:ℕ)+1 ∧ (j:ℕ)≤(i:ℕ)+1)
    (h : (i,e)∉crossoverSourceExceptionalCuts L) :
    crossoverPinnedSourceEntry P F D B v i e=crossoverPinnedSourceEntry P F D B 0 i e := by
  apply crossoverPinnedSourceEntry_potential_difference_zero_of_constant_cut _ _ _ _ _ _ _ hS
  intro j hj
  have hDist := hSupport j hj
  have he₀ : e≠i := fun he ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inl he))⟩)
  have he₁ : (e:ℕ)+1≠i := fun he ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inr he))⟩)
  have hne : (e:ℕ)≠i := fun he ↦ he₀ (Fin.ext he)
  change ((e:ℕ)<(j:ℕ) ↔ (e:ℕ)<(i:ℕ))
  omega

theorem crossoverPinnedSourceEntry_potential_difference_zero_on_ring
    {l : ℕ} (F : Fin (l+1) → M) (D B : M) (v : Fin (l+1) → ℂ)
    (i e : Fin (l+1)) (hS : IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F j : M).det)
    (h : (i,e)∉crossoverSourceExceptionalCuts (l+1)) :
    crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B v i e=
      crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e := by
  apply crossoverPinnedSourceEntry_potential_difference_zero_off_exceptionalCuts _ _ _ _ _ _ _ hS ?_ h
  have hFirst : (i:ℕ)≠0 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hi⟩)
  have hLast : (i:ℕ)+1≠l+1 := fun hi ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl hi)⟩)
  intro j hj
  have hAdj : Adjacent i j := by
    by_contra hj'
    exact hj (ite_eq_right hj')
  rcases hAdj with rfl | hNext | hPrev
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hNext
    omega
  · by_cases hjL : (j:ℕ)+1=l+1
    · rw [hjL,Nat.mod_self] at hPrev
      exact (hFirst hPrev.symm).elim
    · rw [Nat.mod_eq_of_lt (by omega)] at hPrev
      omega

/-- Squared Hilbert--Schmidt size of a perturbation with at most four
exceptional cuts per site, measured after the microscopic rescaling. -/
theorem crossoverSourceExceptionalCuts_sq_sum_le {L : ℕ} {W₀ C : ℝ}
    (hL : 0<L) (hW : 0<W₀) (g : Fin L × Fin L → ℝ)
    (hZero : ∀ x∉crossoverSourceExceptionalCuts L, g x=0)
    (hBound : ∀ x∈crossoverSourceExceptionalCuts L, |g x|≤C/Real.sqrt ((L:ℝ)*W₀)) :
    (∑ x, (g x)^2)≤4*C^2/W₀ := by
  have hWL : 0<(L:ℝ)*W₀ := mul_pos (by exact_mod_cast hL) hW
  have hSum : (∑ x, (g x)^2)=∑ x∈crossoverSourceExceptionalCuts L, (g x)^2 := by
    unfold crossoverSourceExceptionalCuts
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [hZero x (fun h ↦ hx (Finset.mem_filter.mp h).2),zero_pow (by decide)]
  rw [hSum]
  calc
    _ ≤ ∑ _x∈crossoverSourceExceptionalCuts L, (C/Real.sqrt ((L:ℝ)*W₀))^2 := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound x hx) _
    _ = ((crossoverSourceExceptionalCuts L).card:ℝ)*(C/Real.sqrt ((L:ℝ)*W₀))^2 := by simp
    _ ≤ ((4*L:ℕ):ℝ)*(C/Real.sqrt ((L:ℝ)*W₀))^2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_crossoverSourceExceptionalCuts_le L) (sq_nonneg _)
    _ = _ := by
      push_cast
      rw [div_pow,Real.sq_sqrt hWL.le]
      field_simp

end NHBandPoisson
