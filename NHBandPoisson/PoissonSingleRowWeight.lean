module

public import NHBandPoisson.PoissonSingleRowSlice

/-! The weight identity on an open spectral slice, for every row
separately. Truncate the weight on increasing measurable sets. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

set_option maxHeartbeats 700000 in
theorem probeRowSlice_eq_weighted (hW : 0 < W) (hn : 0 < n) (i j : Site W n) (z : ℂ) :
    ((W*n:ℕ):ℝ≥0∞)⁻¹ • boxRowSpectralSlice (probeOpenSupport W n) i z =
      finiteOpenDensity W n z • (openPointwiseSpectralMatrixKernel j z).withDensity
        (probeRowWeight i z) := by
  let K := openPointwiseSpectralMatrixKernel j
  let d := finiteOpenDensity W n
  let γ := probeRowWeight i
  let J := γ 0
  let μ (w : ℂ) := ((W*n:ℕ):ℝ≥0∞)⁻¹ • boxRowSpectralSlice (probeOpenSupport W n) i w
  let ν (w : ℂ) := d w • (K w).withDensity (γ w)
  have hγ (w : ℂ) : Measurable (γ w) := measurable_probeRowWeight i w
  change μ z=ν z
  ext S hS
  let T (B : BandMatrix W n) := B+z • 1
  have hT : Measurable T := (continuous_id.add continuous_const).measurable
  let c (k : ℕ) : ℝ≥0∞ := ((k+1:ℕ):ℝ≥0∞)
  have hc₀ (k : ℕ) : c k≠0 := by simp [c]
  have hc₁ (k : ℕ) : c k≠⊤ := ENNReal.natCast_ne_top _
  let Sₙ (k : ℕ) := S ∩ {A | γ z A≤c k}
  have hSₙ (k : ℕ) : MeasurableSet (Sₙ k) := hS.inter (measurableSet_le (hγ z) measurable_const)
  have hMono : Monotone Sₙ := by
    intro k m hnm A hA
    have he : c k≤c m := by
      change ((k+1:ℕ):ℝ≥0∞)≤((m+1:ℕ):ℝ≥0∞)
      exact_mod_cast Nat.succ_le_succ hnm
    exact ⟨hA.1,hA.2.trans he⟩
  have hUnion : (⋃ k,Sₙ k)=S := by
    ext A
    constructor
    · intro hA
      obtain ⟨k,hn⟩ := mem_iUnion.mp hA
      exact hn.1
    · intro hA
      obtain ⟨k,hn⟩ := exists_nat_ge (γ z A).toReal
      refine mem_iUnion.mpr ⟨k, hA, ?_⟩
      have hfin : γ z A≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      apply (ENNReal.toReal_le_toReal hfin (hc₁ k)).mp
      exact hn.trans (by simp only [c,ENNReal.toReal_natCast]; exact_mod_cast Nat.le_succ k)
  have hEqₙ (k : ℕ) : μ z (Sₙ k)=ν z (Sₙ k) := by
    let V := (T ⁻¹' S) ∩ {B | J B≤c k}
    have hV : MeasurableSet V := (hT hS).inter (measurableSet_le (hγ 0) measurable_const)
    let I : BandMatrix W n→ℝ≥0∞ := V.indicator 1
    let F (B : BandMatrix W n) := J B*I B
    let G (B : BandMatrix W n) := (c k)⁻¹*F B
    have hI : Measurable I := measurable_const.indicator hV
    have hF : Measurable F := (hγ 0).mul hI
    have hG : Measurable G := hF.const_mul _
    have hIb (B : BandMatrix W n) : I B≤1 := by
      by_cases hB : B∈V <;> simp [I,hB]
    have hGb (B : BandMatrix W n) : G B≤1 := by
      by_cases hB : B∈V
      · have hJ : J B≤c k := hB.2
        change (c k)⁻¹*(J B*I B)≤1
        rw [show I B=1 from Set.indicator_of_mem hB _,mul_one,← ENNReal.inv_mul_cancel (hc₀ k) (hc₁ k)]
        exact mul_le_mul' le_rfl hJ
      · simp [G,F,I,hB]
    let H (B : BandMatrix W n) := (c k)⁻¹ * I B
    have hH : Measurable H := hI.const_mul _
    have hHb (B : BandMatrix W n) : H B ≤ 1 := by
      have hc : 1 ≤ c k := by unfold c; exact_mod_cast (show 1 ≤ k+1 by omega)
      exact (mul_le_mul_right (hIb B) _).trans (by simpa using ENNReal.inv_le_one.mpr hc)
    have he (B : BandMatrix W n) : γ 0 B * H B = G B := mul_left_comm _ _ _
    have hTest := probeRow_shifted_identity hW hn i j hH hG hHb hGb he z
    have hIndicator (A : BandMatrix W n) : I (A-z • 1)=(Sₙ k).indicator 1 A := by
      have he : T (A-z • 1)=A := sub_add_cancel ..
      have hJ : J (A-z • 1)=γ z A := (probeRowWeight_shift i z A).symm
      have hh : A-z • 1∈V ↔ A∈Sₙ k := by
        change (T (A-z • 1)∈S ∧ J (A-z • 1)≤c k) ↔ (A∈S ∧ γ z A≤c k)
        rw [he,hJ]
      by_cases hA : A∈Sₙ k
      · simp only [I,Set.indicator_of_mem (hh.mpr hA),Set.indicator_of_mem hA,Pi.one_apply]
      · simp only [I,Set.indicator_of_notMem (fun h ↦ hA (hh.mp h)),Set.indicator_of_notMem hA]
    have hR (A : BandMatrix W n) : G (A-z • 1) =
        (c k)⁻¹ * (Sₙ k).indicator (γ z) A := by
      unfold G F
      rw [hIndicator,show J (A-z • 1)=γ z A from (probeRowWeight_shift i z A).symm]
      by_cases ha : A ∈ Sₙ k <;> simp [ha]
    have hL (A : BandMatrix W n) : H (A-z • 1) = (c k)⁻¹ * (Sₙ k).indicator 1 A :=
      congrArg (fun t ↦ (c k)⁻¹ * t) (hIndicator A)
    simp_rw [hL,hR] at hTest
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hc₀ k)),
      lintegral_indicator_one (hSₙ k),lintegral_const_mul _ ((hγ z).indicator (hSₙ k)),
      lintegral_indicator (hSₙ k),mul_left_comm, mul_left_comm (finiteOpenDensity W n z)] at hTest
    unfold μ ν
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,withDensity_apply _ (hSₙ k)]
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (hc₁ k))
      (ENNReal.inv_ne_top.mpr (hc₀ k))).mp hTest
  calc
    μ z S = ⨆ n,μ z (Sₙ n) := by rw [← hMono.measure_iUnion,hUnion]
    _ = ⨆ n,ν z (Sₙ n) := by simp only [hEqₙ]
    _ = ν z S := by rw [← hMono.measure_iUnion,hUnion]

end NHBandPoisson

