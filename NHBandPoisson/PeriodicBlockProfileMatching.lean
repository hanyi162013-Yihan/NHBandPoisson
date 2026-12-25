module

public import NHBandPoisson.PeriodicEigenlineBlockProfile
public import NHBandPoisson.PeriodicLocationSharedMatching

/-! The shared eigenline matching controls the complete left and
right block-mass profiles in Lévy-Prokhorov distance. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped Matrix

namespace NHBandPoisson

def BlockProfileWindowMatchesWithin {W L : ℕ} (r : ℝ) (k : ℕ) (B : Set ℂ)
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State) : Prop :=
  ∃ e : RightSpectralWindowLabels s z A B ≃
      SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) B,
    ∃ f : ∀ b : Bool, RightSpectralWindowLabels s z A B ≃
        SpectralWindowLabels (periodicLocationPoints false b s z A) B,
      ∀ i b,
        (spectralWindowPoint i).1 = (spectralWindowPoint (f b i)).1 ∧
          dist (spectralWindowPoint (f b i)).1 (spectralWindowPoint (e i)).1 ≤ r ∧
          levyProkhorovDist (periodicLocationBlockProfile b A (f b i).val).toMeasure
            (Measure.dirac (unitBlockLocation (spectralWindowPoint (e i)).2)) ≤ r

theorem blockProfileWindowMatchesWithin_of_concentration {W L : ℕ} {r d : ℝ} (hd : 0 ≤ d)
    (k : ℕ) (B : Set ℂ) (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State)
    (hA : A.charpoly.Separable) (hAdj : Aᴴ.charpoly.Separable)
    (hMass : periodicBlockMassConcentrates ((fun w : ℂ ↦ (s : ℂ) * (w - z)) ⁻¹' B) (d ^ 2) A)
    (hMatch : MarkedWindowMatchesTogetherWithin r k B s z A x) :
    BlockProfileWindowMatchesWithin (r + d) k B s z A x := by
  obtain ⟨e, f, hf⟩ := hMatch
  refine ⟨e, f false, fun i b ↦ ⟨(hf i false b).1, ?_, ?_⟩⟩
  · exact ((le_max_left _ _).trans (hf i false b).2).trans (le_add_of_nonneg_right hd)
  · let j := f false b i
    let a := unitBlockLocation (spectralWindowPoint j).2
    let c := unitBlockLocation (spectralWindowPoint (e i)).2
    let ν := (periodicLocationBlockProfile b A j.val).toMeasure
    have h₁ : levyProkhorovDist ν (Measure.dirac a) ≤ d :=
      levyProkhorovDist_periodicLocationBlockProfile_le s z hA hAdj hd hMass b j.val j.property
    have h₂ : levyProkhorovDist (Measure.dirac a) (Measure.dirac c) ≤ r :=
      (levyProkhorovDist_locationDirac_le a c).trans
        ((dist_unitBlockLocation_le _ _).trans ((le_max_right _ _).trans (hf i false b).2))
    change levyProkhorovDist ν (Measure.dirac c) ≤ _
    exact (levyProkhorovDist_triangle _ (Measure.dirac a) _).trans
      (by simpa only [add_comm d r] using add_le_add h₁ h₂)

theorem BlockProfileWindowMatchesWithin.mono {W L : ℕ} {r R : ℝ} (h : r ≤ R)
    {k : ℕ} {B : Set ℂ} {s : ℝ} {z : ℂ} {A : BandMatrix W L} {x : MarkedPoissonSample.State}
    (hMatch : BlockProfileWindowMatchesWithin r k B s z A x) :
    BlockProfileWindowMatchesWithin R k B s z A x := by
  obtain ⟨e, f, hf⟩ := hMatch
  exact ⟨e, f, fun i b ↦ ⟨(hf i b).1, (hf i b).2.1.trans h, (hf i b).2.2.trans h⟩⟩

end NHBandPoisson
