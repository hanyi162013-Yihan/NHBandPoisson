module

public import NHBandPoisson.NormalizedPinnedOuterProduct

/-! Extension by zero keeps the active outer product's norm and trace
when the adjacency rules agree on the retained sites. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Frobenius

namespace NHBandPoisson

variable {W ℓ r : ℕ}

noncomputable def extendBandVector (e : Site W r ↪ Site W ℓ) (v : BandVector W r) : BandVector W ℓ :=
  Function.extend e v 0

@[simp] theorem extendBandVector_apply_embedding (e : Site W r ↪ Site W ℓ) (v : BandVector W r) (i : Site W r) :
    extendBandVector e v (e i)=v i :=
  e.injective.extend_apply v 0 i

theorem extendBandVector_apply_exterior (e : Site W r ↪ Site W ℓ) (v : BandVector W r)
    {i : Site W ℓ} (hi : i∉Set.range e) :
    extendBandVector e v i=0 :=
  Function.extend_apply' (f := (e : Site W r → Site W ℓ)) v (0 : BandVector W ℓ) i
    (fun h ↦ hi h)

theorem measurable_extendBandVector_apply {Ω : Type*} [MeasurableSpace Ω]
    (e : Site W r ↪ Site W ℓ) (v : Ω → BandVector W r)
    (hv : ∀ i, Measurable (fun x ↦ v x i)) (i : Site W ℓ) :
    Measurable (fun x ↦ extendBandVector e (v x) i) := by
  by_cases hi : i∈Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simpa only [extendBandVector_apply_embedding] using hv j
  · simp only [extendBandVector_apply_exterior e _ hi]
    exact measurable_const

private theorem sum_extendByZero {M : Type*} [AddCommMonoid M]
    (e : Site W r ↪ Site W ℓ) (f : Site W ℓ → M)
    (h : ∀ i∉Set.range e, f i=0) :
    ∑ i, f i=∑ j : Site W r, f (e j) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply h
  rintro ⟨j,rfl⟩
  exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem activePinnedOuterProduct_extend_apply
    (R : Fin ℓ → Fin ℓ → Prop) (S : Fin r → Fin r → Prop) [DecidableRel R] [DecidableRel S]
    (e : Site W r ↪ Site W ℓ) (h : ∀ x y, R (e x).1 (e y).1 ↔ S x.1 y.1)
    (l r' : BandVector W r) (x y : Site W r) :
    activePinnedOuterProduct R (extendBandVector e l) (extendBandVector e r') (e x) (e y) =
      activePinnedOuterProduct S l r' x y := by
  simp only [activePinnedOuterProduct,extendBandVector_apply_embedding,h x y]

theorem trace_normalizedPinnedOuterProduct_extend
    (R : Fin ℓ → Fin ℓ → Prop) (S : Fin r → Fin r → Prop) [DecidableRel R] [DecidableRel S]
    (e : Site W r ↪ Site W ℓ) (h : ∀ x y, R (e x).1 (e y).1 ↔ S x.1 y.1)
    (l r' : BandVector W r) :
    Matrix.trace (normalizedPinnedOuterProduct R (extendBandVector e l) (extendBandVector e r')) =
      Matrix.trace (normalizedPinnedOuterProduct S l r') := by
  let A := activePinnedOuterProduct R (extendBandVector e l) (extendBandVector e r')
  let B := activePinnedOuterProduct S l r'
  have hA (x y : Site W r) : A (e x) (e y)=B x y :=
    activePinnedOuterProduct_extend_apply R S e h l r' x y
  have hZeroL (x y : Site W ℓ) (hx : x∉Set.range e) : A x y=0 := by
    simp [A,activePinnedOuterProduct,extendBandVector_apply_exterior e _ hx]
  have hZeroR (x y : Site W ℓ) (hy : y∉Set.range e) : A x y=0 := by
    simp [A,activePinnedOuterProduct,extendBandVector_apply_exterior e _ hy]
  have hMass : matrixSquareMass A=matrixSquareMass B := by
    unfold matrixSquareMass
    rw [sum_extendByZero e _ (fun y hy ↦ by simp [hZeroR _ y hy])]
    apply Finset.sum_congr rfl
    intro y _
    rw [sum_extendByZero e _ (fun x hx ↦ by simp [hZeroL x _ hx])]
    exact Finset.sum_congr rfl (fun x _ ↦ by rw [hA x y])
  have hNorm : ‖A‖=‖B‖ := by
    have hSq : ‖A‖^2=‖B‖^2 := by rw [frobenius_norm_sq_eq_matrixSquareMass,frobenius_norm_sq_eq_matrixSquareMass,hMass]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.ge)
  have hTr : A.trace=B.trace := by
    unfold Matrix.trace Matrix.diag
    rw [sum_extendByZero e _ (fun i hi ↦ hZeroL i i hi)]
    exact Finset.sum_congr rfl (fun i _ ↦ hA i i)
  change Matrix.trace (normalizeByNorm A)=Matrix.trace (normalizeByNorm B)
  rw [normalizeByNorm,normalizeByNorm,Matrix.trace_smul,Matrix.trace_smul,hNorm,hTr]

end NHBandPoisson
