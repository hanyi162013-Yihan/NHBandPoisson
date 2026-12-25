module

public import NHBandPoisson.BandPairChartSplit
public import NHBandPoisson.LinearMapBlockTriangular
public import NHBandPoisson.PinnedResidualComplexDeriv

/-! The two-line chart leaves its free entries fixed. The determinant
therefore comes from differentiating the two groups of pivot entries. -/

@[expose] public section

open scoped Matrix Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W ℓ : ℕ} {G : BandPairSupport ℓ}

noncomputable def assembleBandPairRowsLinear :
    BandPairRows G W →ₗ[ℂ] BandMatrix W ℓ where
  toFun := assembleBandPairRows G
  map_add' x y := by
    ext i j
    by_cases h : G.adjacent i.1 j.1 <;> simp [assembleBandPairRows,h]
  map_smul' c x := by
    ext i j
    by_cases h : G.adjacent i.1 j.1 <;> simp [assembleBandPairRows,h]

noncomputable def assembleBandPairRowsCLM :
    BandPairRows G W →L[ℂ] BandMatrix W ℓ :=
  assembleBandPairRowsLinear.toContinuousLinearMap

noncomputable def bandPinnedPairMatrix (q : BandPairPivots G W) (i : Site W ℓ)
    (x : BandPairChartCoordinates q) : BandMatrix W ℓ :=
  assembleBandPairRows G (bandPinnedPairChartRows q i x)

theorem hasFDerivAt_bandPinnedPairMatrix (q : BandPairPivots G W) (i : Site W ℓ)
    (hq : ∀ r, q r≠bandPairDiagonalLabel G r)
    (x : BandPairChartCoordinates q) (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    HasFDerivAt (bandPinnedPairMatrix q i)
      (assembleBandPairRowsCLM.comp ((bandPairSplitRowsEquiv q hq).symm.toContinuousLinearMap.comp
        (fderiv ℂ (bandPinnedPairChart q i) x))) x := by
  let F := assembleBandPairRowsCLM (W := W) (G := G)
  let T := (bandPairSplitRowsEquiv q hq).symm.toContinuousLinearMap
  let f := bandPinnedPairChart q i
  have h : HasFDerivAt f (fderiv ℂ f x) x :=
    (differentiableAt_bandPinnedPairChart q i x hx).hasFDerivAt
  have hT (u : BandPairChartCoordinates q) : T u=bandPairJoinRows q u := by
    apply (bandPairSplitRowsEquiv q hq).injective
    change (bandPairSplitRowsEquiv q hq) ((bandPairSplitRowsEquiv q hq).symm u)=
      bandPairSplitRows q (bandPairJoinRows q u)
    rw [ContinuousLinearEquiv.apply_symm_apply,bandPairSplitRows_joinRows q hq]
  have hEq : F ∘ (T ∘ f)=bandPinnedPairMatrix q i := by
    funext u
    change assembleBandPairRows G (T (f u))=_
    rw [hT]
    exact congrArg (assembleBandPairRows G) (bandPairJoinRows_splitRows q _)
  rw [← hEq]
  exact F.hasFDerivAt.comp x (T.hasFDerivAt.comp x h)

theorem bandPinnedPairChart_fderiv_snd (q : BandPairPivots G W) (i : Site W ℓ)
    {x : BandPairChartCoordinates q} (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q)
    (h : BandPairChartCoordinates q) :
    (fderiv ℂ (bandPinnedPairChart q i) x h).2=h.2 := by
  let E := BandVector W ℓ × BandVector W ℓ
  let F := BandPairFreeRows q
  let f := bandPinnedPairChart q i
  let p : E × F →L[ℂ] F := ContinuousLinearMap.snd ℂ E F
  have hd := (differentiableAt_bandPinnedPairChart q i x hx).hasFDerivAt
  have he : (p : E × F → F) ∘ f = p := funext (bandPinnedPairChart_free q i)
  have ht : HasFDerivAt p (p.comp (fderiv ℂ f x)) x := he ▸ p.hasFDerivAt.comp x hd
  exact congrArg (fun L : E × F →L[ℂ] F ↦ L h) (ht.unique p.hasFDerivAt)

theorem det_bandPinnedPairChart_fderiv_eq_pivotDerivative (q : BandPairPivots G W) (i : Site W ℓ)
    {x : BandPairChartCoordinates q} (hx : bandPinnedPairVector i x.1∈bandPairChartDomain q) :
    let E := BandVector W ℓ × BandVector W ℓ
    let F := BandPairFreeRows q
    let D := (fderiv ℂ (bandPinnedPairChart q i) x).toLinearMap
    LinearMap.det D=LinearMap.det ((LinearMap.fst ℂ E F).comp (D.comp (LinearMap.inl ℂ E F))) :=
  det_of_snd_eq _ (bandPinnedPairChart_fderiv_snd q i hx)

end NHBandPoisson
