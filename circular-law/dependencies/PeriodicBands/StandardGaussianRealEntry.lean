module

public import PeriodicBands.RealEntryLaw
public import EllipticLaw.Appendix.GaussianMoments

/-! # The actual real standard Gaussian reference entry law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def standardGaussianRealEntryLaw : RealEntryLaw where
  law := gaussianReal 0 1
  probability := inferInstance
  memLp := by simpa only [id_eq] using! (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num))
  centered := by simpa using (integral_id_gaussianReal (μ := 0) (v := 1))
  variance := by simpa using EllipticLaw.gaussianReal_centered_secondMoment 1

def withGaussianEntryFamily {F : Type*} (laws : F → RealEntryLaw) : F ⊕ Unit → RealEntryLaw :=
  Sum.elim laws (fun _ => standardGaussianRealEntryLaw)

theorem withGaussianEntryFamily_original {F : Type*} (laws : F → RealEntryLaw) (f : F) :
    withGaussianEntryFamily laws (Sum.inl f) = laws f := rfl

theorem withGaussianEntryFamily_gaussian {F : Type*} (laws : F → RealEntryLaw) :
    withGaussianEntryFamily laws (Sum.inr ()) = standardGaussianRealEntryLaw := rfl

end PeriodicBands
