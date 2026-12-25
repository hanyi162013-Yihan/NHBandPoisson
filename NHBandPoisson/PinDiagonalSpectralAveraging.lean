module

public import NHBandPoisson.PinSpectralBranches

/-! Sum the scalar spectral branches to obtain the diagonal averaging identity. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal Polynomial

namespace NHBandPoisson

variable {W ℓ : ℕ}

private noncomputable def pinDiagonalSymbolic (A : BandMatrix W ℓ) (i : Site W ℓ) :
    Matrix (Site W ℓ) (Site W ℓ) ℂ[X] :=
  A.map Polynomial.C + Matrix.single i i Polynomial.X

private theorem pinDiagonalSymbolic_eval (A : BandMatrix W ℓ) (i : Site W ℓ) (d : ℂ) :
    (pinDiagonalSymbolic A i).map (Polynomial.evalRingHom d) = addPinDiagonal A i d := by
  change (pinDiagonalSymbolic A i).map (Polynomial.evalRingHom d) =
    A + Matrix.single i i d
  rw [pinDiagonalSymbolic, Matrix.map_add _ (map_add _), Matrix.map_single _ _ _ (Polynomial.evalRingHom d)]
  have hC : (Polynomial.evalRingHom d : ℂ[X] → ℂ) ∘ Polynomial.C = id := by
    funext x
    exact Polynomial.eval_C
  have hX : (Polynomial.evalRingHom d) Polynomial.X = d := Polynomial.eval_X
  rw [Matrix.map_map, hC, hX, Matrix.map_id]

/-- The non-simple pin diagonals form a finite set whenever one simple
diagonal is available. -/
theorem finite_pinDiagonal_not_simple (A : BandMatrix W ℓ) (i : Site W ℓ)
    (hA : ∃ d, (addPinDiagonal A i d).charpoly.Separable) :
    {d : ℂ | ¬(addPinDiagonal A i d).charpoly.Separable}.Finite := by
  let p := spectralResultant (pinDiagonalSymbolic A i)
  have hEval (d : ℂ) : p.eval d = spectralResultant (addPinDiagonal A i d) := by
    change Polynomial.evalRingHom d (spectralResultant (pinDiagonalSymbolic A i)) = _
    rw [← spectralResultant_map, pinDiagonalSymbolic_eval]
  have hp : p ≠ 0 := by
    obtain ⟨d, hd⟩ := hA
    intro hz
    have h := (spectralResultant_ne_zero_iff _).mpr hd
    rw [← hEval, hz, Polynomial.eval_zero] at h
    exact h rfl
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro d hd
  change p.eval d = 0
  rw [hEval]
  by_contra h
  exact hd ((spectralResultant_ne_zero_iff _).mp h)

private theorem ae_pinDiagonal_simple (hW : 0 < W) (A : BandMatrix W ℓ) (i : Site W ℓ)
    (hA : ∃ d, (addPinDiagonal A i d).charpoly.Separable) :
    ∀ᵐ d ∂entryLaw W, (addPinDiagonal A i d).charpoly.Separable := by
  let : NullSingletonClass (entryLaw W) := entryLaw_nullSingletonClass hW
  rw [ae_iff]
  exact (finite_pinDiagonal_not_simple A i hA).measure_zero _

private theorem ae_pinSpectralDomain (A : BandMatrix W ℓ) (i : Site W ℓ)
    (hA : ∃ d, (addPinDiagonal A i d).charpoly.Separable) :
    ∀ᵐ z : ℂ ∂volume, (principalMinor A i).charpoly.eval z ≠ 0 ∧
      (addPinDiagonal A i (pinSpectralParameter A i z)).charpoly.Separable := by
  let B := {d : ℂ | ¬(addPinDiagonal A i d).charpoly.Separable}
  let Q := (principalMinor A i).charpoly
  let V := {z : ℂ | Q.IsRoot z} ∪ ⋃ d ∈ B, {z : ℂ | (addPinDiagonal A i d).charpoly.IsRoot z}
  have hQ : {z : ℂ | Q.IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (principalMinor A i).charpoly_monic.ne_zero
  have hB : B.Finite := finite_pinDiagonal_not_simple A i hA
  have hV : V.Finite := hQ.union (hB.biUnion fun d _ ↦
    Polynomial.finite_setOfPred_isRoot (addPinDiagonal A i d).charpoly_monic.ne_zero)
  have h : ∀ᵐ z : ℂ ∂volume, z ∉ V := by
    rw [ae_iff]
    simpa using hV.measure_zero (volume : Measure ℂ)
  filter_upwards [h] with z hz
  have hQ₀ : Q.eval z ≠ 0 := fun hzero ↦ hz (Or.inl hzero)
  refine ⟨hQ₀, ?_⟩
  by_contra hs
  let d := pinSpectralParameter A i z
  have hd : d ∈ B := hs
  have hr := (isRoot_addPinDiagonal_iff_eq_parameter A i z d hQ₀).mpr rfl
  exact hz (Or.inr (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨hd,hr⟩⟩))

private theorem sum_lintegral_pinSpectralBranch_eq (A : BandMatrix W ℓ) (i : Site W ℓ)
    (hA : ∃ d, (addPinDiagonal A i d).charpoly.Separable)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    (∑ j, ∫⁻ z in pinSpectralBranch A i j, g z) = ∫⁻ z, g z := by
  classical
  simp_rw [← lintegral_indicator (measurableSet_pinSpectralBranch A i _)]
  rw [← lintegral_finsetSum _ (fun j _ ↦ hg.indicator (measurableSet_pinSpectralBranch A i j))]
  apply lintegral_congr_ae
  filter_upwards [ae_pinSpectralDomain A i hA] with z hz
  let d := pinSpectralParameter A i z
  let B := addPinDiagonal A i d
  have hr := (isRoot_addPinDiagonal_iff_eq_parameter A i z d hz.1).mpr rfl
  have hm := (Polynomial.mem_roots B.charpoly_monic.ne_zero).mpr hr
  obtain ⟨j,hj⟩ := (mem_roots_iff_exists_orderedEigenvalues B z).mp hm
  have hmem : z ∈ pinSpectralBranch A i j := ⟨hz.1,hz.2,hj⟩
  rw [Finset.sum_eq_single j, Set.indicator_of_mem hmem]
  · intro k _ hne
    apply Set.indicator_of_notMem
    intro hk
    exact hne (orderedEigenvalues_injective_of_separable hz.2 (hk.2.2.trans hj.symm))
  · exact fun hp ↦ (hp (Finset.mem_univ _)).elim

/-- Averaging the squared diagonal cofactor ratio against one Gaussian
diagonal produces an explicit spectral integral for every measurable mark. -/
theorem lintegral_gaussian_diagonal_spectralAveraging (hW : 0 < W) (A : BandMatrix W ℓ) (i : Site W ℓ)
    (hA : ∃ d, (addPinDiagonal A i d).charpoly.Separable)
    {F : ℂ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ d, ∑ j, ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i d) i
        (orderedEigenvalues (addPinDiagonal A i d) j)) *
        F (orderedEigenvalues (addPinDiagonal A i d) j,d) ∂entryLaw W) =
      ∫⁻ z, entryDensity W (pinSpectralParameter A i z) * F (z,pinSpectralParameter A i z) := by
  let T := pinSpectralParameter A i
  let E (j : Fin (Fintype.card (Site W ℓ))) (d : ℂ) := orderedEigenvalues (addPinDiagonal A i d) j
  let G (j : Fin (Fintype.card (Site W ℓ))) (d : ℂ) :=
    ENNReal.ofReal (pinDiagonalResidueWeight (addPinDiagonal A i d) i (E j d)) * F (E j d,d)
  have hG (j : Fin (Fintype.card (Site W ℓ))) : Measurable (G j) := by
    have hE : Measurable (E j) := (measurable_orderedEigenvalues.eval (a := j)).comp
      (continuous_addPinDiagonal A i).measurable
    exact (ENNReal.measurable_ofReal.comp ((measurable_pinDiagonalResidueWeight_joint A i).comp
      (hE.prodMk measurable_id))).mul (hF.comp (hE.prodMk measurable_id))
  have h₁ (j : Fin (Fintype.card (Site W ℓ))) :
      (∫⁻ d, G j d ∂entryLaw W) = ∫⁻ d in goodPinDiagonalBranch A i j, G j d ∂entryLaw W := by
    rw [← lintegral_indicator (measurableSet_goodPinDiagonalBranch A i j)]
    apply lintegral_congr_ae
    filter_upwards [ae_pinDiagonal_simple hW A i hA] with d hd
    by_cases hQ : (principalMinor A i).charpoly.eval (E j d) = 0
    · have hZ : G j d = 0 := by
        simp only [G, pinDiagonalResidueWeight, principalMinor_addPinDiagonal, hQ,
          zero_div, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, zero_mul]
      rw [hZ]
      exact (Set.indicator_apply_eq_zero.mpr fun _ ↦ hZ).symm
    · exact (Set.indicator_of_mem (show d ∈ goodPinDiagonalBranch A i j from ⟨hd,hQ⟩) _).symm
  have h₂ (j : Fin (Fintype.card (Site W ℓ))) :
      (∫⁻ d, G j d ∂entryLaw W) = ∫⁻ z in pinSpectralBranch A i j, entryDensity W (T z) * F (z,T z) :=
    (h₁ j).trans (lintegral_pinSpectralBranch_gaussian hW A i j hF)
  change (∫⁻ d, ∑ j, G j d ∂entryLaw W) = _
  rw [lintegral_finsetSum _ (fun j _ ↦ hG j)]
  simp_rw [h₂]
  have hT := measurable_pinSpectralParameter A i
  exact sum_lintegral_pinSpectralBranch_eq A i hA
    (((measurable_entryDensity W).comp hT).mul (hF.comp (measurable_id.prodMk hT)))

end NHBandPoisson
