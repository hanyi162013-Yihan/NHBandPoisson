module

public import NHBandPoisson.MeasurableFiniteRanks
public import NHBandPoisson.PoissonNearestWindowReadout

/-! The marked points closest to the unfolding center converge
jointly, in their actual spectral order, on the full coupling. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology Classical

namespace NHBandPoisson

def nearestFiniteMarkedPoint {I : Type*} [Fintype I] [LinearOrder I]
    (p : I → ℂ × ℝ) (r : ℕ) : ℂ × ℝ :=
  finiteRankedReadout (fun i ↦ ‖(p i).1‖) p (0, 0) r

theorem finiteTieRank_eq_windowRank {I : Type*} [Fintype I] [LinearOrder I]
    (p : I → ℂ × ℝ) {k : ℕ} (i : SpectralWindowLabels p (ball (0 : ℂ) k))
    (hUnique : ∀ j : SpectralWindowLabels p (ball (0 : ℂ) k),
      spectralWindowRadius j = spectralWindowRadius i → j = i) :
    finiteTieRank (fun j ↦ ‖(p j).1‖) i.val = finiteStrictRank spectralWindowRadius i := by
  let B := ball (0 : ℂ) k
  let f (j : I) := ‖(p j).1‖
  let a (j : I) := toLex (f j, j)
  have hRank (j : I) : a j < a i.val ↔ f j < f i.val := by
    rw [Prod.Lex.toLex_lt_toLex]
    refine ⟨fun h ↦ h.elim id (fun he ↦ ?_), Or.inl⟩
    have hMem : (p j).1 ∈ B := by
      have hi := i.property
      rw [show (p i.val).1 ∈ B ↔ f i.val < k by simp [B, f, mem_ball, dist_zero_right]] at hi
      simpa [B, f, mem_ball, dist_zero_right] using he.1.trans_lt hi
    have h := hUnique ⟨j, hMem⟩ he.1
    exact (he.2.ne (congrArg Subtype.val h)).elim
  have hMem (j : I) (h : f j < f i.val) : (p j).1 ∈ B := by
    have hi : f i.val < k := by simpa [B, f, mem_ball, dist_zero_right] using i.property
    simpa [B, f, mem_ball, dist_zero_right] using h.trans hi
  let e : {j : I // a j < a i.val} ≃ {j : SpectralWindowLabels p B // spectralWindowRadius j < spectralWindowRadius i} :=
    ⟨fun j ↦ ⟨⟨j.val, hMem j.val ((hRank j.val).mp j.property)⟩, (hRank j.val).mp j.property⟩,
      fun j ↦ ⟨j.val.val, (hRank j.val.val).mpr j.property⟩, fun j ↦ by cases j; rfl,
      fun j ↦ by cases j; rfl⟩
  unfold finiteTieRank finiteStrictRank
  convert Fintype.card_congr e using 1 <;>
    exact congrArg (fun F : Fintype _ ↦ @Fintype.card _ F) (Subsingleton.elim _ _)

theorem nearestFiniteMarkedPoint_eq_windowPoint {I : Type*} [Fintype I] [LinearOrder I]
    (p : I → ℂ × ℝ) {k r : ℕ} (i : SpectralWindowLabels p (ball (0 : ℂ) k))
    (hUnique : Injective (spectralWindowRadius (p := p) (B := ball (0 : ℂ) k)))
    (hRank : finiteStrictRank spectralWindowRadius i = r) :
    nearestFiniteMarkedPoint p r = spectralWindowPoint i := by
  apply finiteRankedReadout_eq
  exact (finiteTieRank_eq_windowRank p i (fun _ h ↦ hUnique h)).trans hRank

def periodicNearestMarkedPoint {W L : ℕ} (maximizer b : Bool) (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) (r : ℕ) : ℂ × ℝ :=
  nearestFiniteMarkedPoint (periodicLocationPoints maximizer b s z A) r

theorem measurable_periodicNearestMarkedPoint {W L : ℕ} (maximizer b : Bool) (s : ℝ) (z : ℂ)
    (r : ℕ) : Measurable (fun A : BandMatrix W L ↦ periodicNearestMarkedPoint maximizer b s z A r) := by
  have hP (j : Fin (Fintype.card (Site W L))) : Measurable (fun A : BandMatrix W L ↦
      periodicLocationPoints maximizer b s z A j) := by
    cases maximizer
    · exact measurable_snd.comp ((measurable_pi_apply (b, j)).comp (measurable_periodicBarycenterAtoms s z))
    · exact measurable_snd.comp ((measurable_pi_apply (b, j)).comp (measurable_periodicMaximizerAtoms s z))
  exact measurable_finiteRankedReadout _ (fun j ↦ (continuous_norm.measurable.comp
    (measurable_fst.comp (hP j)))) _ hP (0, 0) r

theorem dist_periodicNearestMarkedPoint_le_of_radialMatching {W L : ℕ} {r : ℝ} {k l : ℕ}
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) (x : MarkedPoissonSample.State)
    (hInj : Injective (spectralWindowRadius (p := MarkedPoissonSample.annularLocationPoints k x)
      (B := ball (0 : ℂ) k)))
    (j : SpectralWindowLabels (MarkedPoissonSample.annularLocationPoints k x) (ball (0 : ℂ) k))
    (hj : finiteStrictRank spectralWindowRadius j = l)
    (h : MarkedWindowMatchesInRadialOrderWithin r k (ball (0 : ℂ) k) s z A x)
    (maximizer b : Bool) :
    dist (periodicNearestMarkedPoint maximizer b s z A l) (spectralWindowPoint j) ≤ r := by
  obtain ⟨e, f, hf⟩ := h
  let g := f maximizer b
  let v := g (e.symm j)
  have hv := (hf (e.symm j) maximizer b).2
  rw [Equiv.apply_symm_apply] at hv
  have hRank (u : SpectralWindowLabels (periodicLocationPoints maximizer b s z A) (ball (0 : ℂ) k)) :
      finiteStrictRank spectralWindowRadius u = finiteStrictRank spectralWindowRadius (e (g.symm u)) := by
    have h := (hf (g.symm u) maximizer b).2.2
    change finiteStrictRank spectralWindowRadius (g (g.symm u)) = _ at h
    rwa [Equiv.apply_symm_apply] at h
  have hU : Injective (spectralWindowRadius (p := periodicLocationPoints maximizer b s z A)
      (B := ball (0 : ℂ) k)) := by
    intro u v he
    have hp : finiteStrictRank spectralWindowRadius u = finiteStrictRank spectralWindowRadius v := by
      unfold finiteStrictRank
      let D := SpectralWindowLabels (periodicLocationPoints maximizer b s z A) (ball (0 : ℂ) k)
      exact Fintype.card_congr' (congrArg (fun (a : ℝ) ↦ {i : D // spectralWindowRadius i < a}) he)
    rw [hRank u, hRank v] at hp
    exact g.symm.injective (e.injective (finiteStrictRank_injective spectralWindowRadius hInj hp))
  change dist (nearestFiniteMarkedPoint (periodicLocationPoints maximizer b s z A) l) (spectralWindowPoint j) ≤ _
  rw [nearestFiniteMarkedPoint_eq_windowPoint _ v hU (hv.2.trans hj)]
  exact hv.1

end NHBandPoisson
