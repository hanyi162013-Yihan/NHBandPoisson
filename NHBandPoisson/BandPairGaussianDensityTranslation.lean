module

public import NHBandPoisson.BandPairGaussianDensity
public import NHBandPoisson.PairGaussianTranslation

/-! The density in active coordinates has the Frobenius Gaussian
translation factor used in the marked pair estimate. -/

@[expose] public section

open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W ℓ : ℕ}

private theorem sum_bandPairActive_norm_sq_eq_frobenius (Spt : BandPairSupport ℓ) (A : BandMatrix W ℓ)
    (hA : ∀ i j, ¬Spt.adjacent i.1 j.1 → A i j=0) :
    (∑ p : SupportedBoxEntry (Spt.entries W), ‖A p.val.1 p.val.2‖^2)=gaussianBandFrobeniusSq A := by
  classical
  let f (p : SupportedBoxEntry (Spt.entries W)) := ‖A p.val.1 p.val.2‖^2
  rw [← (bandPairRowIndexEquiv Spt W).sum_comp f,Fintype.sum_sigma]
  unfold gaussianBandFrobeniusSq
  apply Finset.sum_congr rfl
  intro i _
  let g (j : Site W ℓ) := ‖A i j‖^2
  let S := Finset.univ.filter (fun j : Site W ℓ ↦ Spt.adjacent i.1 j.1)
  change (∑ j : BandPairActive Spt i, g j.val)=∑ j, g j
  calc
    _ = ∑ j ∈ S, g j := by
      unfold S
      rw [← Finset.subtype_univ]
      exact Finset.sum_subtype_eq_sum_filter (s := Finset.univ) g
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have h : ¬Spt.adjacent i.1 j.1 := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [g,hA i j h]

theorem bandPairActiveGaussianDensity_eq_frobenius (Spt : BandPairSupport ℓ) (hW : 0<W) (A : BandMatrix W ℓ)
    (hA : ∀ i j, ¬Spt.adjacent i.1 j.1 → A i j=0) :
    bandPairActiveGaussianDensity Spt A =
      ENNReal.ofReal ((3*(W:ℝ)/Real.pi)^Fintype.card (SupportedBoxEntry (Spt.entries W))*
        Real.exp (-(3*(W:ℝ))*gaussianBandFrobeniusSq A)) := by
  unfold bandPairActiveGaussianDensity
  simp_rw [entryDensity_eq_radial hW]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,← Real.exp_sum,← Finset.mul_sum,sum_bandPairActive_norm_sq_eq_frobenius Spt A hA]

theorem bandPairActiveGaussianDensity_translate (Spt : BandPairSupport ℓ) (hW : 0<W) (A P : BandMatrix W ℓ) (ζ : ℂ)
    (hA : ∀ i j, ¬Spt.adjacent i.1 j.1 → A i j=0)
    (hP : ∀ i j, ¬Spt.adjacent i.1 j.1 → P i j=0) :
    bandPairActiveGaussianDensity Spt (A+ζ • P)=bandPairActiveGaussianDensity Spt A*
      ENNReal.ofReal (Real.exp (-(3*(W:ℝ)*gaussianBandFrobeniusSq P)*‖ζ‖^2)*
        ‖Complex.exp (-(3*(W:ℂ))*gaussianBandPairing P A*ζ)‖^2) := by
  have hSupp (i j : Site W ℓ) (h : ¬Spt.adjacent i.1 j.1) : (A+ζ • P) i j=0 := by
    simp [hA i j h,hP i j h]
  rw [bandPairActiveGaussianDensity_eq_frobenius Spt hW _ hSupp,bandPairActiveGaussianDensity_eq_frobenius Spt hW A hA,
    show -(3*(W:ℝ))=-3*(W:ℝ) by ring,exp_gaussianBand_translate,← mul_assoc,
    ENNReal.ofReal_mul (by positivity : 0≤
      (3*(W:ℝ)/Real.pi)^Fintype.card (SupportedBoxEntry (Spt.entries W))*
         Real.exp ((-3*(W:ℝ))*gaussianBandFrobeniusSq A))]

end NHBandPoisson
