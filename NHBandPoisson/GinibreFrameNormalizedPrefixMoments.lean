module

public import NHBandPoisson.GinibreFrameNormalizedRowMoments

/-! The maximum of all weighted shear prefixes keeps the square-root
length-to-width scale after integrating over the frozen fields. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

open GinibreFrameBulkParameters

variable {δ : ℝ} {k n : ℕ}

section

local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "R" => GinibreTangentShearComponent k
local notation "T" => RingIncrements (n+1)
local notation "M" => Matrix D D ℂ

def ginibreWeightedShearPrefixMax (E : I → M) (j : D) (x : R → T) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
    (fun i ↦ ‖∑ t ∈ prefixBonds i, (ginibreTangentConjugateShearRow x t ᵥ* E t) j‖)

theorem norm_ginibreWeightedShear_prefix_le_max (E : I → M) (j : D) (x : R → T) (i : I) :
    ‖∑ t ∈ prefixBonds i, (ginibreTangentConjugateShearRow x t ᵥ* E t) j‖≤
      ginibreWeightedShearPrefixMax E j x :=
  Finset.le_sup' (f:=fun i ↦ ‖∑ t ∈ prefixBonds i, (ginibreTangentConjugateShearRow x t ᵥ* E t) j‖)
    (Finset.mem_univ i)

theorem ginibreWeightedShearPrefixMax_nonneg (E : I → M) (j : D) (x : R → T) :
    0≤ginibreWeightedShearPrefixMax E j x :=
  (norm_nonneg _).trans (norm_ginibreWeightedShear_prefix_le_max E j x 0)

theorem ginibreWeightedShearPrefixMax_le (E : I → M) (j : D) (x : R → T) :
    ginibreWeightedShearPrefixMax E j x≤ginibreWeightedShearPrefixEnvelope E j x := by
  unfold ginibreWeightedShearPrefixMax
  exact Finset.sup'_le _ _ (fun i _ ↦ norm_ginibreWeightedShear_prefix_le E j x i)

theorem measurable_ginibreWeightedShearPrefixMax (j : D) :
    Measurable (fun z : (I → M) × (R → T) ↦ ginibreWeightedShearPrefixMax z.1 j z.2) := by
  let f (i : I) (z : (I → M) × (R → T)) :=
    ‖∑ t ∈ prefixBonds i, (ginibreTangentConjugateShearRow z.2 t ᵥ* z.1 t) j‖
  have hf (i : I) : Measurable (f i) := (measurable_ginibreWeightedShear_sum (prefixBonds i) j).norm
  have h := Finset.measurable_sup' (f:=f) Finset.univ_nonempty (fun i _ ↦ hf i)
  convert h using 1
  funext z
  exact (Finset.sup'_apply (s:=Finset.univ) Finset.univ_nonempty f z).symm

end

def ginibreFrameSplitNormalizedWeightedPrefix (j : Fin k)
    (p : GinibreFrameBulkParameters δ) (z : SplitSamples k p) : ℝ :=
  ginibreWeightedShearPrefixMax (ginibreTangentFrozenClosingWeight z.1) j z.2/p.scale

theorem measurable_ginibreFrameSplitNormalizedWeightedPrefix (j : Fin k) (p : GinibreFrameBulkParameters δ) :
    Measurable (ginibreFrameSplitNormalizedWeightedPrefix j p) := by
  let I := Fin (p.sitesMinusOne+1)
  let E := ginibreTangentFrozenClosingWeight (k:=k) (n:=p.sitesMinusOne)
  let r (z : SplitSamples k p) : (I → Matrix (Fin k) (Fin k) ℂ) × ShearSamples k p := (E z.1,z.2)
  have hE : Measurable E := measurable_ginibreTangentFrozenClosingWeight
  have hr : Measurable r := (hE.comp measurable_fst).prodMk measurable_snd
  have hMs : Measurable (fun z : (I → Matrix (Fin k) (Fin k) ℂ) × ShearSamples k p ↦
      ginibreWeightedShearPrefixMax z.1 j z.2) := measurable_ginibreWeightedShearPrefixMax j
  exact (hMs.comp hr).div_const _

set_option maxHeartbeats 5000000 in
theorem uniformPowerIntegralBounds_ginibreFrameSplitNormalizedWeightedPrefix
    (hδ : 0<δ) (hδ' : δ≤1) (k : ℕ) (j : Fin k)
    (h : UniformPowerIntegralBounds (tangentLaw k) (ginibreFrameNormalizedPrefixDeviation (δ:=δ) (k:=k))) :
    UniformPowerIntegralBounds (ginibreFrameSplitLaw k) (ginibreFrameSplitNormalizedWeightedPrefix (δ:=δ) j) := by
  have hOne := UniformPowerIntegralBounds.const (μ:=frozenLaw (δ:=δ) k) 1
  have hA := hOne.add (uniformPowerIntegralBounds_ginibreFrameFrozenCenteredWeightBound hδ hδ' k h)
  apply UniformPowerIntegralBounds.of_even (measurable_ginibreFrameSplitNormalizedWeightedPrefix j)
  intro m
  obtain ⟨D,hD,hRow⟩ := exists_ginibreWeightedShearPrefixEnvelope_evenMoments hδ hδ' k m
  obtain ⟨C,hC,hMom⟩ := hA.bound ((m+1)*2)
  refine ⟨ENNReal.ofReal D*C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro p
  let r := (m+1)*2
  let A (f : FrozenSamples k p) := 1+ginibreFrameFrozenCenteredWeightBound p f
  let G (z : SplitSamples k p) := ENNReal.ofReal (|ginibreFrameSplitNormalizedWeightedPrefix j p z|^r)
  have hPoint (f : FrozenSamples k p) :
      (∫⁻ z, G (f,z) ∂p.shearLaw k)≤ENNReal.ofReal D*ENNReal.ofReal (|A f|^r) := by
    let E := ginibreTangentFrozenClosingWeight f
    let Q := ginibreWeightedShearPrefixEnvelope E j
    have hA₀ : 0<A f := by unfold A; positivity [ginibreFrameFrozenCenteredWeightBound_pos p f]
    have hQ₀ (x : ShearSamples k p) : 0≤Q x := ginibreWeightedShearPrefixEnvelope_nonneg _ _ _
    have hC₀ := hRow p.mark_nonneg p.mark_bulk p.width_pos p.sitesMinusOne E j hA₀
      (fun i b ↦ norm_ginibreTangentFrozenClosingWeight_le p f i b j)
    have hI : Integrable (fun x ↦ (Q x)^r) (p.shearLaw k) := hC₀.1
    have hB : (∫ x, (Q x)^r ∂p.shearLaw k)≤D*(A f*p.scale)^r := hC₀.2
    have hSub (x : ShearSamples k p) : G (f,x)≤ENNReal.ofReal ((p.scale⁻¹*Q x)^r) := by
      unfold G ginibreFrameSplitNormalizedWeightedPrefix
      rw [abs_of_nonneg (div_nonneg (ginibreWeightedShearPrefixMax_nonneg _ _ _) p.scale_pos.le)]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (div_nonneg (ginibreWeightedShearPrefixMax_nonneg _ _ _) p.scale_pos.le)
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (ginibreWeightedShearPrefixMax_le E j x) p.scale_pos.le
    refine (lintegral_mono hSub).trans ((lintegral_ofReal_mul_pow_le hQ₀ r hI hD.le
      (inv_nonneg.mpr p.scale_pos.le) hB).trans_eq ?_)
    rw [abs_of_pos hA₀,show p.scale⁻¹*(A f*p.scale)=A f by field_simp [p.scale_pos.ne']]
  change (∫⁻ z, G z ∂(p.frozenLaw k).prod (p.shearLaw k))≤_
  refine (lintegral_prod_le G).trans ((lintegral_mono hPoint).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hMom p) _

end NHBandPoisson
