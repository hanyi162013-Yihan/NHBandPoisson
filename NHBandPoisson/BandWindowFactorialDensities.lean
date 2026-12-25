module

public import NHBandPoisson.OrderedFactorialSubconfigurations
public import NHBandPoisson.RingSpectralFactorialIntensity

/-! The window thinning tests read the actual eigenvalues and use the
same normalization as the band's ordered factorial intensity. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped BigOperators Topology ENNReal Classical

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem factorial_mul_windowSubconfigurationSum {I : Type*} [Fintype I]
    (B : Set ℂ) (x : I → ℂ) (k : ℕ) (f : List ℂ → ℝ) (hf : ∀ l t, l.Perm t → f l = f t) :
    (k.factorial:ℝ)*windowSubconfigurationSum f k (FinitePlanarPoisson.windowState B x) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin k ↪ I ↦ ∀ i, x (e i) ∈ B),
        f (List.ofFn (x ∘ e)) := by
  classical
  let S := FinitePlanarPoisson.selectedIndices B x
  let E := (Fintype.equivFin S).symm
  let J : Fin (Fintype.card S) ↪ I := E.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hMem (i : I) : i ∈ S ↔ x i ∈ B := by simp [S,FinitePlanarPoisson.selectedIndices]
  have hList : windowStatePoints (FinitePlanarPoisson.windowState B x) = List.ofFn (x ∘ J) := by
    unfold windowStatePoints FinitePlanarPoisson.windowState
    change List.ofFn (fun i : Fin (Fintype.card S) ↦ (FinitePlanarPoisson.enumeratedState S x).2 i.val) = _
    congr 1
    funext i
    simp only [FinitePlanarPoisson.enumeratedState,dite_eq_left i.isLt]
    rfl
  let e : (Fin k ↪ Fin (Fintype.card S)) ≃ {v : Fin k ↪ I // ∀ i, x (v i) ∈ B} :=
    { toFun := fun p ↦ ⟨p.trans J,fun i ↦ (hMem _).mp (E (p i)).property⟩
      invFun := fun v ↦ ((v.val.codRestrict (fun j ↦ j ∈ S)
        (fun i ↦ (hMem _).mpr (v.property i))).trans E.symm.toEmbedding)
      left_inv := fun p ↦ Embedding.ext_iff.mpr fun i ↦ by
        change E.symm ⟨(E (p i)).val,_⟩ = p i
        exact E.symm_apply_apply _
      right_inv := fun v ↦ Subtype.ext (Embedding.ext_iff.mpr fun i ↦ by
        change (E (E.symm ⟨v.val i,_⟩)).val = v.val i
        rw [Equiv.apply_symm_apply]) }
  rw [windowSubconfigurationSum,hList,← sum_embeddings_eq_factorial_mul_sublistsLen _ _ hf]
  calc
    _ = ∑ v : {v : Fin k ↪ I // ∀ i, x (v i) ∈ B}, f (List.ofFn (x ∘ v.val)) := e.sum_comp _
    _ = _ := (Finset.sum_subtype
      (Finset.univ.filter (fun e : Fin k ↪ I ↦ ∀ i, x (e i) ∈ B))
      (fun e ↦ Finset.mem_filter_univ e)
      (fun e : Fin k ↪ I ↦ f (List.ofFn (x ∘ e)))).symm

def windowTupleSet (B : Set ℂ) (k : ℕ) : Set (Fin k → ℂ) :=
  Set.univ.pi (fun _ : Fin k ↦ B)

theorem measurableSet_windowTupleSet {B : Set ℂ} (hB : MeasurableSet B) (k : ℕ) :
    MeasurableSet (windowTupleSet B k) := by
  change MeasurableSet (Set.univ.pi fun _ : Fin k ↦ B)
  exact MeasurableSet.univ_pi fun _ ↦ hB

theorem windowTupleMeasure_restrict_volume (B : Set ℂ) (k : ℕ) :
    windowTupleMeasure ((volume : Measure ℂ).restrict B) k =
      (windowTupleMeasure volume k).restrict (windowTupleSet B k) := by
  change _ = (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℂ))).restrict
    (Set.univ.pi fun _ : Fin k ↦ B)
  exact (Measure.restrict_pi_pi (fun _ : Fin k ↦ (volume : Measure ℂ)) (fun _ ↦ B)).symm

end NHBandPoisson
