module

public import NHBandPoisson.NearestPartitionConvexHull
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.Maps.Proper.Basic

/-! For a compact set of centers, ties between two positions that
occur only at a supporting line have zero product area. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set

namespace NHBandPoisson.PlanarPoissonSample

theorem volume_complex_realLinearLevel_eq_zero (a b t : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    (volume : Measure ℂ) {z | a*z.re + b*z.im = t} = 0 := by
  let D : Set (ℝ × ℝ) := {z | a*z.1 + b*z.2 = t}
  have hD : MeasurableSet D :=
    (isClosed_eq ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const).measurableSet
  have hNull : ((volume : Measure ℝ).prod volume) D = 0 := by
    rcases h with ha | hb
    · have hZero (y : ℝ) : volume ((fun x : ℝ ↦ (x, y)) ⁻¹' D) = 0 := by
        apply measure_mono_null (t := {((t-b*y)/a)})
        · intro x hx
          change a*x + b*y = t at hx
          apply mem_singleton_iff.mpr
          apply (eq_div_iff ha).mpr
          linarith only [hx]
        · exact measure_singleton _
      rw [Measure.prod_apply_symm hD]
      simp_rw [hZero, lintegral_zero]
    · have hZero (x : ℝ) : volume (Prod.mk x ⁻¹' D) = 0 := by
        apply measure_mono_null (t := {((t-a*x)/b)})
        · intro y hy
          change a*x + b*y = t at hy
          apply mem_singleton_iff.mpr
          apply (eq_div_iff hb).mpr
          linarith only [hy]
        · exact measure_singleton _
      rw [Measure.prod_apply hD]
      simp_rw [hZero, lintegral_zero]
  change volume (Complex.measurableEquivRealProd ⁻¹' D) = 0
  rw [← Measure.map_apply Complex.measurableEquivRealProd.measurable hD,
    Complex.volume_preserving_equiv_real_prod.map_eq, Measure.volume_eq_prod]
  exact hNull

def weakCompactPreference (K : Set ℂ) : Set (ℂ × ℂ) :=
  {p | ∀ c ∈ K, dist p.1 c ≤ dist p.2 c}

def strictCompactPreference (K : Set ℂ) : Set (ℂ × ℂ) :=
  {p | ∀ c ∈ K, dist p.1 c < dist p.2 c}

theorem isClosed_weakCompactPreference (K : Set ℂ) : IsClosed (weakCompactPreference K) := by
  have hEq : weakCompactPreference K = ⋂ c : K, {p : ℂ × ℂ | dist p.1 c.val ≤ dist p.2 c.val} := by
    ext p
    simp only [weakCompactPreference, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h c ↦ h c.val c.property, fun h c hc ↦ h ⟨c, hc⟩⟩
  rw [hEq]
  exact isClosed_iInter fun _ ↦ isClosed_le (continuous_fst.dist continuous_const) (continuous_snd.dist continuous_const)

theorem isOpen_strictCompactPreference {K : Set ℂ} (hK : IsCompact K) :
    IsOpen (strictCompactPreference K) := by
  let Q : Set ((ℂ × ℂ) × K) :=
    {p | dist p.1.2 p.2.val ≤ dist p.1.1 p.2.val}
  have hQ : IsClosed Q := isClosed_le
    ((continuous_snd.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd))
    ((continuous_fst.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd))
  have hEq : (strictCompactPreference K)ᶜ = Prod.fst '' Q := by
    ext p
    change (¬ ∀ c ∈ K, dist p.1 c < dist p.2 c) ↔ p ∈ Prod.fst '' Q
    constructor
    · intro h
      push Not at h
      obtain ⟨c, hc, hle⟩ := h
      exact ⟨(p, ⟨c, hc⟩), hle, rfl⟩
    · rintro ⟨⟨p', c⟩, hle, rfl⟩ h
      exact (h c.val c.property).not_ge hle
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hCl : IsClosed (Prod.fst '' Q) := isClosedMap_fst_of_compactSpace _ hQ
  rw [← hEq] at hCl
  exact isClosed_compl_iff.mp hCl

set_option maxHeartbeats 11500000 in
theorem volume_weakCompactPreference_sdiff_strict_eq_zero {K : Set ℂ} (hK : IsCompact K) :
    (volume : Measure (ℂ × ℂ)) (weakCompactPreference K \ strictCompactPreference K) = 0 := by
  let H := weakCompactPreference K \ strictCompactPreference K
  have hH : MeasurableSet H :=
    (isClosed_weakCompactPreference K).measurableSet.diff (isOpen_strictCompactPreference hK).measurableSet
  let T (p : ℂ × ℂ) := (p.2, p.1 + p.2)
  have hT : MeasurePreserving T (volume : Measure (ℂ × ℂ)) volume :=
    measurePreserving_prod_add_swap_right _ _
  have hPre : MeasurableSet (T ⁻¹' H) := hT.measurable hH
  rw [← hT.map_eq, Measure.map_apply hT.measurable hH, Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null hPre
  filter_upwards [Measure.ae_ne (volume : Measure ℂ) (0 : ℂ)] with w hw
  have hN : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (Complex.ext h.1 h.2)
  by_cases hK₀ : K.Nonempty
  · let L (c : ℂ) := w.re * c.re + w.im * c.im
    have hL : Continuous L := (continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)
    obtain ⟨c, hc, hMax⟩ := hK.exists_isMaxOn hK₀ hL.continuousOn
    have hSq (z d : ℂ) : dist (w+z) d^2 - dist z d^2 = ‖w‖^2 + 2*(L z - L d) := by
      rw [sq_dist_difference_complex]
      simp only [L, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      ring
    apply measure_mono_null (t := {z : ℂ | w.re*z.re + w.im*z.im = L c - ‖w‖^2/2})
    · intro z hz
      change (∀ d ∈ K, dist z d ≤ dist (w+z) d) ∧ ¬(∀ d ∈ K, dist z d < dist (w+z) d) at hz
      have hE := hz.2
      push Not at hE
      obtain ⟨d, hd, he⟩ := hE
      have hZ := le_antisymm (hz.1 d hd) he
      have h0 : 0 ≤ ‖w‖^2 + 2*(L z - L c) := by
        rw [← hSq]
        exact sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hz.1 c hc))
      have h1 := hSq z d
      rw [hZ, sub_self] at h1
      have hM : L d ≤ L c := hMax hd
      change L z = _
      linarith only [h0, h1, hM]
    · exact volume_complex_realLinearLevel_eq_zero _ _ _ hN
  · have hEmpty : K = ∅ := not_nonempty_iff_eq_empty.mp hK₀
    simp [T, H, strictCompactPreference, hEmpty]

end NHBandPoisson.PlanarPoissonSample
