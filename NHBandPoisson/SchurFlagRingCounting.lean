module

public import NHBandPoisson.SchurFlagSupportLaw
public import NHBandPoisson.SchurFlagInvariantRoots
public import NHBandPoisson.RingSpectralFactorialIntensity

/-! Identify the almost-sure count of regular Schur fibres with the
ordered factorial intensity of the actual sampled matrix. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {W L n k m : ℕ}
local notation "R" => Fin k ⊕ Fin m
local notation "E" => SchurFlagChartCoordinates k m

def schurFlagRingLayout (h : L*W = n+1) (hkm : k+m = n+1) : R ≃ Site W L :=
  (schurFlagFinIndex hkm).trans (schurRingSiteIndex h).symm

def schurFlagRingPivots (d : R ≃ Site W L) (hk : k ≤ W) :
    SchurFlagSupportedPivots (k := k) (schurFlagReindexedRingSupport d) :=
  fun r ↦
    { toFun := fun j ↦ ⟨d.symm ((d r).1,Fin.castLE hk j),by
        change Adjacent (d r).1 (d (d.symm ((d r).1,Fin.castLE hk j))).1
        rw [d.apply_symm_apply]
        exact Or.inl rfl⟩
      inj' := fun _ _ h ↦ Fin.ext (congrArg (fun u : Site W L ↦ u.2.val)
        (d.symm.injective (congrArg Subtype.val h))) }

private theorem schurFlagRingPivot_action_block
    (h : L*W = n+1) (hkm : k+m = n+1) (hk : k ≤ W)
    (V : Matrix R (Fin k) ℂ) (r : R) :
    let d := schurFlagRingLayout h hkm
    let q := schurFlagRingPivots d hk
    let U := V.submatrix (schurFlagFinIndex hkm).symm id
    schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding _ q) V r =
      (U.submatrix (schurRingPivotBlock h hk (d r).1) id)ᵀ := by
  intro d q U
  ext i j
  rfl

set_option maxHeartbeats 2000000 in
theorem sum_ringSchurFlags_ae
    (h : L*W = n+1) (hkm : k+m = n+1) (hW : 0 < W) (hk : k ≤ W) :
    ∀ᵐ X ∂matrixLaw W L,
      let d := schurFlagRingLayout h hkm
      let Y := X.submatrix d d
      let q := schurFlagRingPivots d hk
      Y.charpoly.Separable ∧
      (∀ x : SchurFlagInvariantPoints Y, ∀ r,
        (schurFlagRowPivotBlock (schurFlagSupportedPivotEmbedding _ q)
          (schurFlagLocalFrame x.val) r).det ≠ 0) ∧
      ∀ g : (Fin k → ℂ) → ℝ≥0∞,
        (∑' x : SchurFlagInvariantPoints Y, g (schurFlagChartEigenvalues x.val)) =
          ∑ e : Fin k ↪ BandEigenvalueIndex W L, g (orderedEigenvalues X ∘ e) := by
  filter_upwards [ae_charpoly_separable (ℓ := L) hW,
    ae_ringSchurChart_existsUnique_of_ordered_roots h hkm hW hk,
    ae_ringSchurFrameMinors_ne_zero h hW hk] with X hS hC hR
  intro d Y q
  let d₀ := schurFlagFinIndex hkm
  let Q := X.submatrix (schurRingSiteIndex h).symm (schurRingSiteIndex h).symm
  have hQ : Q.charpoly = X.charpoly := Matrix.charpoly_reindex (schurRingSiteIndex h) X
  have hY : Y.charpoly = X.charpoly := Matrix.charpoly_reindex d.symm X
  have hYQ : Y = Q.submatrix d₀ d₀ := rfl
  have hCard : Fintype.card (Site W L) = n+1 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,h]
  let t : Fin (n+1) ≃ BandEigenvalueIndex W L := finCongr hCard.symm
  let z := orderedEigenvalues X ∘ t
  have hz : Function.Injective z := (orderedEigenvalues_injective_of_separable hS).comp t.injective
  have hzQ : Finset.univ.val.map z = Q.charpoly.roots := by
    dsimp only [z]
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv,Fin.univ_val_map,
      orderedEigenvalues_multiset,hQ]
  have hzY : Finset.univ.val.map z = Y.charpoly.roots := by rw [hzQ,hQ,hY]
  have hs : Y.charpoly.Separable := hY.symm ▸ hS
  have hExist (e : Fin k ↪ Fin (n+1)) : ∃! x : E,
      Y * schurFlagLocalFrame x = schurFlagLocalFrame x * schurFlagUpperDirection k m x ∧
        ∀ j, schurFlagChartEigenvalues x j = z (e j) := hC z hz hzQ e
  refine ⟨hs,?_,?_⟩
  · intro x r
    let V := schurFlagLocalFrame x.val
    let U := V.submatrix d₀.symm id
    let A := schurFlagUpperDirection k m x.val
    obtain ⟨e,he,_⟩ := existsUnique_schurFlagChartLabels Y hs z hz hzY x
    have hU : Function.Injective U.mulVec := by
      intro a b hab
      apply schurFlagLocalFrame_mulVec_injective x.val
      funext i
      have h := congrFun hab (d₀ i)
      change (∑ j, V (d₀.symm (d₀ i)) j * a j) =
        ∑ j, V (d₀.symm (d₀ i)) j * b j at h
      change (∑ j, V i j * a j) = ∑ j, V i j * b j
      simpa only [Equiv.symm_apply_apply] using h
    have hI : Q*U = U*A := by
      have hh := congrArg (fun M : Matrix R (Fin k) ℂ ↦ M.submatrix d₀.symm id) x.property
      change (Y*V).submatrix d₀.symm id = (V*A).submatrix d₀.symm id at hh
      rw [← Matrix.submatrix_mul_equiv Y V d₀.symm d₀.symm id] at hh
      have hBack : Y.submatrix d₀.symm d₀.symm = Q := by
        rw [hYQ,Matrix.submatrix_submatrix]
        simp
      rwa [hBack] at hh
    have hNZ := hR z hz hzQ e U hU A (schurFlagUpperDirection_isUpperTriangular x.val) he hI (d r).1
    rw [schurFlagRingPivot_action_block h hkm hk, Matrix.det_transpose]
    exact hNZ
  · intro g
    rw [tsum_schurFlagInvariantPoints_eq_sum_embeddings Y hs z hz hzY hExist]
    let u : (Fin k ↪ Fin (n+1)) ≃ (Fin k ↪ BandEigenvalueIndex W L) :=
      { toFun := fun e ↦ e.trans t.toEmbedding
        invFun := fun e ↦ e.trans t.symm.toEmbedding
        left_inv := fun e ↦ Function.Embedding.ext (fun j ↦ t.symm_apply_apply (e j))
        right_inv := fun e ↦ Function.Embedding.ext (fun j ↦ t.apply_symm_apply (e j)) }
    exact u.sum_comp (fun e ↦ g (orderedEigenvalues X ∘ e))

end NHBandPoisson
