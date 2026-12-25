module

public import NHBandPoisson.PinnedEigenvectorMagnitude
public import NHBandPoisson.SpectralRowReindex

/-! The measurable ordered eigenline projectors are equivariant under
permuting the sites, including on the zero-mark exceptional set. -/

@[expose] public section

open scoped Matrix BigOperators

namespace NHBandPoisson

variable {W L : ℕ}

theorem totalMass_comp_siteEquiv (v : BandVector W L) (e : Site W L ≃ Site W L) :
    totalMass (v ∘ e)=totalMass v := by
  simp only [totalMass_eq_sum_site]
  exact e.sum_comp (fun i ↦ ‖v i‖^2)

theorem RightEigenpair.submatrix_siteEquiv {A : BandMatrix W L} {z : ℂ} {v : BandVector W L}
    (h : RightEigenpair A z v) (e : Site W L ≃ Site W L) :
    RightEigenpair (A.submatrix e e) z (v ∘ e) := by
  ext i
  change (∑ j,A (e i) (e j)*v (e j))=z*v (e i)
  rw [e.sum_comp (fun j ↦ A (e i) j*v j)]
  exact congrFun h (e i)

theorem orderedRightLine_submatrix_siteEquiv (A : BandMatrix W L) (e : Site W L ≃ Site W L)
    (j : Fin (Fintype.card (Site W L))) :
    orderedRightLine (A.submatrix e e) j=(orderedRightLine A j).submatrix e e := by
  have hChar := charpoly_submatrix_siteEquiv A e
  have hEig := congrFun (orderedEigenvalues_eq_of_charpoly_eq hChar) j
  by_cases hA : A.charpoly.Separable
  · have hSimple : (A.submatrix e e).charpoly.Separable := hChar.symm ▸ hA
    obtain ⟨v,hv,hvE,hvP⟩ := orderedRightLine_spec hA j
    obtain ⟨w,hw,hwE,hwP⟩ := orderedRightLine_spec hSimple j
    rw [hEig] at hwE
    rw [hwP,hvP]
    exact rightEigenpair_lineProjector_unique hSimple hw ((totalMass_comp_siteEquiv v e).trans hv)
      hwE (hvE.submatrix_siteEquiv e)
  · have hSimple : ¬(A.submatrix e e).charpoly.Separable := hChar.symm ▸ hA
    rw [orderedRightLine,ite_eq_right hSimple,orderedRightLine,ite_eq_right hA,Matrix.submatrix_zero]
    rfl

end NHBandPoisson
