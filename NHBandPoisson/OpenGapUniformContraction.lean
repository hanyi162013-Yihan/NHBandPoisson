module

public import NHBandPoisson.OpenEndpointMomentContinuity
public import NHBandPoisson.FractionalMomentMonotonicity
public import Mathlib.Topology.Order.Compact

/-! A small power and a uniform contraction on compact sets of spectral parameters. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace NHBandPoisson

theorem openEndpointMoment_le_largerPower (W n : ℕ) (z : ℂ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    openEndpointMoment W (n+1) (by omega) z p ≤
      (openEndpointMoment W (n+1) (by omega) z q)^(p/q) := by
  let F (A : BandMatrix W (n+1)) := extractBlock (shiftedBandMatrix A z)⁻¹ 0 (Fin.last n)
  have hF : Measurable F := (measurable_extractBlock W 0 (Fin.last n)).comp
    (measurable_complexMatrixInverse.comp (continuous_shiftedBandMatrix z).measurable)
  exact lintegral_squareMassPower_le_largerPower (openMatrixLaw W (n+1)) F hF hp hpq

theorem openGapMoment_lt_top {W : ℕ} (hW : 0 < W) (n : ℕ) (z : ℂ)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (openSmallPowerGapBase W)^p * openEndpointMoment W (n+1) (by omega) z p < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le (openSmallPowerGapBase_lt_top W).ne)
    (openEndpointMoment_lt_top hW z hp hp' n)

theorem openGapMoment_lt_one_of_largerPower (W n : ℕ) (z : ℂ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : (openSmallPowerGapBase W)^q * openEndpointMoment W (n+1) (by omega) z q < 1) :
    (openSmallPowerGapBase W)^p * openEndpointMoment W (n+1) (by omega) z p < 1 := by
  have hq' : 0 < q := hp.trans_le hpq
  have ht : 0 < p/q := div_pos hp hq'
  refine (mul_le_mul_right (openEndpointMoment_le_largerPower W n z hp hpq) _).trans_lt ?_
  have hE : ((openSmallPowerGapBase W)^q)^(p/q) = (openSmallPowerGapBase W)^p := by
    rw [← ENNReal.rpow_mul, show q*(p/q) = p by field_simp [hq'.ne']]
  rw [← hE, ← ENNReal.mul_rpow_of_nonneg _ _ ht.le]
  exact ENNReal.rpow_lt_one hq ht

theorem exists_openGap_uniform_contraction {W : ℕ} (hW : 0 < W)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ p : ℝ, 0 < p ∧ p ≤ 3/8 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ K,
        (openSmallPowerGapBase W)^p * openEndpointMoment W (n+1) (by omega) z p ≤ ENNReal.ofReal ρ := by
  obtain ⟨n,hn,hPoint⟩ := exists_openGap_pointwise_contraction hW
  let P := {p : ℝ // 0 < p ∧ p ≤ 3/8}
  let U (p : P) : Set ℂ := {z |
    ((openSmallPowerGapBase W)^(p : ℝ) * openEndpointMoment W (n+1) (by omega) z p).toReal < 1}
  have : Nonempty P := ⟨⟨3/8,by norm_num,le_rfl⟩⟩
  have hU (p : P) : IsOpen (U p) :=
    isOpen_lt (continuous_openGapMoment_toReal hW n p.prop.1 p.prop.2) continuous_const
  have hMem (p : P) (z : ℂ) :
      z ∈ U p ↔ (openSmallPowerGapBase W)^(p : ℝ) * openEndpointMoment W (n+1) (by omega) z p < 1 := by
    have hp' : (p : ℝ) < 1 := p.prop.2.trans_lt (by norm_num)
    have h := ENNReal.toReal_lt_toReal (openGapMoment_lt_top hW n z p.prop.1 hp').ne ENNReal.one_ne_top
    simpa only [U, Set.mem_ofPred_eq, ENNReal.toReal_one] using h
  have hCover : K ⊆ ⋃ p, U p := by
    intro z _
    obtain ⟨p,hp,hp',h⟩ := hPoint z
    exact mem_iUnion.mpr ⟨⟨p,hp,hp'⟩,(hMem ⟨p,hp,hp'⟩ z).mpr h⟩
  have hDir : Directed (· ⊆ ·) U := by
    intro p q
    let r : P := ⟨min (p : ℝ) q,lt_min p.prop.1 q.prop.1,
      (min_le_left ..).trans p.prop.2⟩
    refine ⟨r,?_,?_⟩
    · intro z hz
      exact (hMem r z).mpr (openGapMoment_lt_one_of_largerPower W n z r.prop.1 (min_le_left ..)
        ((hMem p z).mp hz))
    · intro z hz
      exact (hMem r z).mpr (openGapMoment_lt_one_of_largerPower W n z r.prop.1 (min_le_right ..)
        ((hMem q z).mp hz))
  obtain ⟨p,hp⟩ := hK.elim_directed_cover U hU hCover hDir
  let f (z : ℂ) := ((openSmallPowerGapBase W)^(p : ℝ) *
    openEndpointMoment W (n+1) (by omega) z p).toReal
  have hf : Continuous f := continuous_openGapMoment_toReal hW n p.prop.1 p.prop.2
  obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hK' hf.continuousOn
  have h₀ : f z₀ < 1 := hp hz₀
  have h₀' : 0 ≤ f z₀ := ENNReal.toReal_nonneg
  let ρ := (1+f z₀)/2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  refine ⟨n,hn,p,p.prop.1,p.prop.2,ρ,hρ,by dsimp [ρ]; linarith,?_⟩
  intro z hz
  have hZ : f z ≤ f z₀ := hmax hz
  have hF : f z ≤ ρ := hZ.trans (by dsimp [ρ]; linarith)
  exact (ENNReal.le_ofReal_iff_toReal_le
    ((openGapMoment_lt_top hW n z p.prop.1 (p.prop.2.trans_lt (by norm_num))).ne) hρ.le).mpr hF

end NHBandPoisson
