module

public import NHBandPoisson.BlockProfileMark

/-! Vague observations of entire block-mass profiles over the
spectral plane, with the Poisson sample marked by Dirac profiles. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped CompactlySupported Topology ENNReal

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev BlockProfilePoint := Bool × (ℂ × BlockProfileMark)

abbrev BlockProfileObservation := LocallyFiniteBorelObservation BlockProfilePoint

def periodicBlockProfileAtom {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (i : Bool × Fin (Fintype.card (Site W L))) : BlockProfilePoint :=
  (i.1, (periodicLocationPoints false i.1 s z A i.2).1, periodicProfileMark i.1 A i.2)

def periodicBlockProfileObservation {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L) :
    BlockProfileObservation :=
  finite (FiniteBorelObservation.ofAtoms Finset.univ (periodicBlockProfileAtom s z A))

theorem measurable_periodicBlockProfileObservation {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicBlockProfileObservation (W := W) (L := L) s z) := by
  apply (continuous_finite_ofAtoms Finset.univ).measurable.comp
  apply Measurable.of_eval
  intro i
  have hSpec : Measurable (fun A : BandMatrix W L ↦ (periodicLocationPoints false i.1 s z A i.2).1) :=
    (measurable_fst.comp measurable_snd).comp
      ((measurable_pi_apply i).comp (measurable_periodicBarycenterAtoms s z))
  exact measurable_const.prodMk (hSpec.prodMk (measurable_periodicProfileMark i.1 i.2))

theorem exists_nat_spectral_bound_on_profileTest (f : C_c(BlockProfilePoint, ℝ)) :
    ∃ k : ℕ, ∀ b w ν, (k : ℝ) ≤ ‖w‖ → f (b, (w, ν)) = 0 := by
  let projection (p : BlockProfilePoint) := p.2.1
  have hc : Continuous projection := continuous_fst.comp continuous_snd
  obtain ⟨R, _, hSupport⟩ := (f.hasCompactSupport.image hc).isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  refine ⟨k, fun b w ν hw ↦ ?_⟩
  by_contra! h
  have hMem : w ∈ ball (0 : ℂ) R :=
    hSupport ⟨(b, (w, ν)), subset_tsupport _ (Function.mem_support.mpr h), rfl⟩
  rw [mem_ball, dist_zero_right] at hMem
  exact (not_lt_of_ge (hk.le.trans hw)) hMem

theorem testIntegral_periodicBlockProfileObservation {W L : ℕ} (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) {B : Set ℂ} (f : C_c(BlockProfilePoint, ℝ))
    (hf : ∀ b w ν, w ∉ B → f (b, (w, ν)) = 0) :
    testIntegral f (periodicBlockProfileObservation s z A) =
      ∑ b : Bool, ∑ i : SpectralWindowLabels (periodicLocationPoints false b s z A) B,
        f (b, (spectralWindowPoint i).1, periodicProfileMark b A i.val) := by
  classical
  rw [periodicBlockProfileObservation, testIntegral_finite_ofAtoms, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  let p := periodicLocationPoints false b s z A
  let g (i : Fin (Fintype.card (Site W L))) := f (b, (p i).1, periodicProfileMark b A i)
  change (∑ i, g i) = ∑ i : {i // (p i).1 ∈ B}, g i.val
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (p i).1 ∈ B
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    exact hf b _ _ hi

namespace MarkedPoissonSample

def profilePoint (p : OrientedBarycenterPoint) : BlockProfilePoint :=
  (p.1, p.2.1, blockDiracMark p.2.2)

theorem continuous_profilePoint : Continuous profilePoint :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_blockDiracMark.comp (continuous_snd.comp continuous_snd)))

def profileAtoms (x : State) : Measure BlockProfilePoint :=
  (atoms x).map profilePoint

instance (x : State) : IsLocallyFiniteMeasure (profileAtoms x) := by
  constructor
  intro p
  obtain ⟨k, hk⟩ := exists_nat_gt ‖p.2.1‖
  let B := (fun q : BlockProfilePoint ↦ q.2.1) ⁻¹' ball (0 : ℂ) k
  have hB : IsOpen B := isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have hp : p ∈ B := by simpa [B, mem_ball, dist_zero_right] using hk
  refine ⟨B, hB.mem_nhds hp, ?_⟩
  rw [profileAtoms, Measure.map_apply continuous_profilePoint.measurable hB.measurableSet]
  change atoms x (spectralBall k) < ∞
  rw [atoms_spectralBall_eq_finsetSum]
  apply (ENNReal.sum_ne_top.mpr (fun m _ ↦ ?_)).lt_top
  exact measure_ne_top ((MarkedPoissonAnnulus.atoms m (x m)).finiteMeasure : Measure OrientedBarycenterPoint) _

def profileConfiguration (x : State) : BlockProfileObservation := ⟨profileAtoms x, inferInstance⟩

private theorem integral_profilePoint_annulus {m : ℕ} (x : MarkedPoissonAnnulus.State m)
    (f : C_c(BlockProfilePoint, ℝ)) :
    (∫ p, f (profilePoint p) ∂(MarkedPoissonAnnulus.configuration m x).measure) =
      ∑ b : Bool, ∑ j : Fin x.1, f (b, ((x.2 j.val).1.val, blockDiracMark (x.2 j.val).2)) := by
  change (∫ p, f (profilePoint p) ∂(∑ i : Bool × Fin x.1,
    Measure.dirac (i.1, ((x.2 i.2.val).1.val, (x.2 i.2.val).2)))) = _
  rw [integral_finsetSum_measure (fun _i _ ↦ integrable_dirac (by simp)), Fintype.sum_prod_type]
  simp only [integral_dirac, profilePoint]

theorem testIntegral_profileConfiguration (x : State) (f : C_c(BlockProfilePoint, ℝ)) {k : ℕ}
    (hf : ∀ b w ν, (k : ℝ) ≤ ‖w‖ → f (b, (w, ν)) = 0) :
    testIntegral f (profileConfiguration x) =
      ∑ m ∈ Finset.range k, ∑ b : Bool, ∑ j : Fin (x m).1,
        f (b, ((x m).2 j.val).1.val, blockDiracMark ((x m).2 j.val).2) := by
  have hM := continuous_profilePoint.measurable
  have hF : Integrable (fun p ↦ f (profilePoint p)) (atoms x) :=
    (integrable_map_measure f.continuous.measurable.aestronglyMeasurable hM.aemeasurable).mp
      (show Integrable f (profileAtoms x) from f.integrable)
  change (∫ p, f p ∂(atoms x).map profilePoint) = _
  have hMeas : AEStronglyMeasurable (fun p : BlockProfilePoint ↦ f p) ((atoms x).map profilePoint) :=
    f.continuous.measurable.aestronglyMeasurable
  rw [integral_map hM.aemeasurable hMeas]
  unfold atoms at hF ⊢
  rw [integral_sum_measure hF]
  simp_rw [integral_profilePoint_annulus]
  apply tsum_eq_sum
  intro m hm
  have hkm : k ≤ m := by simpa using hm
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦
    hf b _ _ (hkm'.trans ((x m).2 j.val).1.property.1)

theorem continuous_profileConfiguration : Continuous profileConfiguration := by
  apply continuous_iff_testIntegral.mpr
  intro f
  obtain ⟨k, hk⟩ := exists_nat_spectral_bound_on_profileTest f
  change Continuous (fun x ↦ testIntegral f (profileConfiguration x))
  simp_rw [fun x ↦ testIntegral_profileConfiguration x f hk]
  apply continuous_finsetSum
  intro m _
  suffices h : Continuous (fun x : MarkedPoissonAnnulus.State m ↦
      ∑ b : Bool, ∑ j : Fin x.1, f (b, (x.2 j.val).1.val, blockDiracMark (x.2 j.val).2)) from
    h.comp (continuous_apply m)
  apply continuous_prod_of_discrete_left.mpr
  intro n
  change Continuous (fun a : ℕ → PlanarPoissonWindow.support m × ℝ ↦
    ∑ b : Bool, ∑ j : Fin n, f (b, (a j.val).1.val, blockDiracMark (a j.val).2))
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetSum
  intro j _
  exact f.continuous.comp (continuous_const.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp (continuous_apply j.val))).prodMk
      (continuous_blockDiracMark.comp (continuous_snd.comp (continuous_apply j.val)))))

theorem testIntegral_profileConfiguration_eq_window (x : State) (f : C_c(BlockProfilePoint, ℝ)) {k : ℕ}
    (hf : ∀ b w ν, (k : ℝ) ≤ ‖w‖ → f (b, (w, ν)) = 0) :
    testIntegral f (profileConfiguration x) =
      ∑ b : Bool, ∑ i : SpectralWindowLabels (annularLocationPoints k x) (ball (0 : ℂ) k),
        f (b, (spectralWindowPoint i).1, blockDiracMark (spectralWindowPoint i).2) := by
  classical
  rw [testIntegral_profileConfiguration x f hf, ← Fin.sum_univ_eq_sum_range
    (fun m : ℕ ↦ ∑ b : Bool, ∑ j : Fin (x m).1,
      f (b, ((x m).2 j.val).1.val, blockDiracMark ((x m).2 j.val).2)), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let p := annularLocationPoints k x
  let g (i : Σ m : Fin k, Fin (x m.val).1) := f (b, (p i).1, blockDiracMark (p i).2)
  change (∑ m : Fin k, ∑ j : Fin (x m.val).1, g ⟨m, j⟩) =
    ∑ i : {i // (p i).1 ∈ ball (0 : ℂ) k}, g i.val
  rw [← Fintype.sum_sigma, ← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (p i).1 ∈ ball (0 : ℂ) k
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]
    exact hf b _ _ (le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hi))

end MarkedPoissonSample

end NHBandPoisson
