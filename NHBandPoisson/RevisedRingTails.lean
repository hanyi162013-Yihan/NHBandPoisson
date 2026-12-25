module

public import NHBandPoisson.RevisedRingCutoffs
public import NHBandPoisson.RevisedRingReduction

/-! Only the uncut exceptional mass remains to be estimated. The
integrability and every domination assertion in the restricted table law
follow from the two exact density identities. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson.RevisedRing

variable {n W : ℕ} {z : ℂ} {T H : ℝ}

theorem integral_loss {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω}
    {F G L : Ω → ℝ} {d : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (hS : MeasurableSet S) (hf : Integrable F ν) (hg : Integrable G ν) (hl : Measurable L)
    (hd : d.toReal = ∫ ω, F ω ∂ν)
    (hb : ∀ᵐ ω ∂ν, |F ω - S.indicator G ω| ≤ L ω)
    (ht : (∫⁻ ω, ENNReal.ofReal (L ω) ∂ν) ≤ ENNReal.ofReal x) :
    |d.toReal - ∫ ω in S, G ω ∂ν| ≤ x := by
  have h₀ : 0 ≤ᵐ[ν] L := hb.mono fun _ h ↦ (abs_nonneg _).trans h
  have hL := (lintegral_ofReal_ne_top_iff_integrable hl.aestronglyMeasurable h₀).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
  rw [hd,← integral_indicator hS,← integral_sub hf (hg.indicator hS)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae
    (hf.sub (hg.indicator hS)).abs hL hb).trans ?_)
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hl.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq (ENNReal.toReal_ofReal hx)

theorem dominated_cut {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω}
    {F G : Ω → ℝ} (hS : MeasurableSet S) (hf : Integrable F ν) (hg : Measurable G)
    (hb : ∀ᵐ ω ∂ν, 0 ≤ G ω ∧ G ω ≤ F ω) :
    Integrable G ν ∧ (∫ ω in S, G ω ∂ν) ≤ ∫ ω, F ω ∂ν := by
  have hG := hf.mono' hg.aestronglyMeasurable (hb.mono fun _ h ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  refine ⟨hG,?_⟩
  rw [← integral_indicator hS]
  apply integral_mono_ae (hG.indicator hS) hf
  filter_upwards [hb] with ω h
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω]
    exact h.2
  · rw [Set.indicator_of_notMem hω]
    exact h.1.trans h.2

theorem exceptional_measurable [NeZero n] :
    Measurable (exceptional (n:=n) W z T (columnEta W)) :=
  ((meas_intensity W z _).add (meas_mark W z _)).sub
    (((meas_intensity W z _).add (meas_mark W z _)).indicator (measurable_good _ _ _ _))

theorem tableLaw_of_exceptional (i : Site W (n+1)) (hW : 0<W) (hn : 4≤n+1)
    (hη : 0 < columnEta W) (hH : 0 ≤ H)
    (hmark : columnRingMarked W (n+1) z =
      ∫⁻ ω, ENNReal.ofReal (fullMark W z ω) ∂jointMeasure i z)
    (ht : (∫⁻ ω, ENNReal.ofReal (exceptional W z T (columnEta W) ω) ∂jointMeasure i z) ≤
      ENNReal.ofReal (H*(W:ℝ)⁻¹^5)) :
    Nonempty (TableLaw W (n+1) z T H) := by
  let ν := jointMeasure i z
  let η := columnEta W
  let S : Set (Position (n+1)) := {ω | good W z T η ω}
  have hS : MeasurableSet S := measurable_good _ _ _ _
  have hn' : 1 < n+1 := by omega
  have hp := joint_positive i z
  have hi₀ : 0 ≤ᵐ[ν] fullIntensity W z := hp.mono fun _ h ↦
    (mask_nonneg (W:=W) (z:=z) (χ:=1) hn' h (fun _ ↦ zero_le_one)).1
  have hm₀ : 0 ≤ᵐ[ν] fullMark W z := hp.mono fun _ h ↦
    (mask_nonneg (W:=W) (z:=z) (χ:=1) hn' h (fun _ ↦ zero_le_one)).2
  have hiM : Measurable (fullIntensity (n:=n+1) W z) := meas_intensity _ _ _
  have hmM : Measurable (fullMark (n:=n+1) W z) := meas_mark _ _ _
  have hi := joint_intensity i z hW hn
  have hiI : Integrable (fullIntensity W z) ν := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hiM.aestronglyMeasurable hi₀,← hi]
    exact finiteRingDensity_ne_top hW (Nat.succ_pos _) _
  have hmI : Integrable (fullMark W z) ν := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hmM.aestronglyMeasurable hm₀,← hmark]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (boxMarkedDensity_one_le _ hW (Nat.succ_pos _) _)
  have hiE : (finiteRingDensity W (n+1) z).toReal = ∫ ω, fullIntensity W z ω ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hi₀ hiM.aestronglyMeasurable,hi]
  have hmE : (columnRingMarked W (n+1) z).toReal = ∫ ω, fullMark W z ω ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae hm₀ hmM.aestronglyMeasurable,hmark]
  have hb := fun B ↦ mask_bounds (W:=W) (z:=z) (T:=T) (n:=n+1) hη B
  have hc₀ := fun B ↦ (hb B).1.trans (hb B).2.1
  have hc₁ := fun B ↦ (hb B).2.2.1
  have hI : Integrable (intensity W z T η) ν :=
    (dominated_cut hS hiI (meas_intensity W z (smoothMask W z T η)) (hp.mono fun _ h ↦
      ⟨(mask_nonneg hn' h hc₀).1,(mask_mono (ψ:=1) hn' h hc₁).1⟩)).1
  have hM : Integrable (mark W z T η) ν :=
    (dominated_cut hS hmI (meas_mark W z (smoothMask W z T η)) (hp.mono fun _ h ↦
      ⟨(mask_nonneg hn' h hc₀).2,(mask_mono (ψ:=1) hn' h hc₁).2⟩)).1
  have hP := dominated_cut hS hmI (meas_mark W z (plusMask W z T η)) (hp.mono fun _ h ↦
    ⟨(mask_nonneg hn' h (fun B ↦ (hb B).2.2.2.1)).2,
      (mask_mono (ψ:=1) hn' h (fun B ↦ (hb B).2.2.2.2)).2⟩)
  have he : markPlus (n:=n+1) W z T η = fun ω ↦ (sample W z (plusMask W z T η) ω).mark :=
    funext (markPlus_eq _ _ _ _)
  refine ⟨ν.restrict S,ae_restrict_mem hS,hI.restrict,hM.restrict,?_,?_,?_,?_⟩
  · rw [he]
    exact hP.1.restrict
  · rw [he,hmE]
    exact hP.2
  · exact integral_loss (by positivity) hS hiI hI exceptional_measurable hiE
      (hp.mono fun _ h ↦ (cutoff_loss (W:=W) (z:=z) (T:=T) hn' h hη).1) ht
  · rw [abs_sub_comm]
    exact integral_loss (by positivity) hS hmI hM exceptional_measurable hmE
      (hp.mono fun _ h ↦ (cutoff_loss (W:=W) (z:=z) (T:=T) hn' h hη).2) ht

/-- Total mass lost by the sharp cutoff, under the actual pair of uncut
Kac–Rice insertions. The underlying measure is fixed, including the forced
count weights and the pinned chart. -/
def RingExceptionalMass : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : ℝ, 0 < A → ∃ T ≥ 0, ∃ H ≥ 0, ∀ᶠ W : ℕ in atTop,
    ∀ n : ℕ, ∀ hW : 0<W, W ≤ n+1 → ((n+1:ℕ):ℝ) ≤ A*((W:ℝ)*Real.log (2*(W:ℝ))) →
      ∀ᵐ z : ℂ, z ∈ bulk δ →
       (∫⁻ ω, ENNReal.ofReal (exceptional W z T (columnEta W) ω)
          ∂jointMeasure (firstBandSite hW (Nat.succ_pos n)) z) ≤
        ENNReal.ofReal (H*(W:ℝ)⁻¹^5)

theorem ringColumnComparison_of_exceptional (h : RingExceptionalMass) : RingColumnComparison := by
  apply ringColumnComparison_of_tableLaw
  intro δ hδ hδ' A hA
  obtain ⟨T,hT,H,hH,ht⟩ := h δ hδ hδ' A hA
  refine ⟨T,hT,H,hH,?_⟩
  filter_upwards [ht,large_eventually hδ hT,eventually_ge_atTop 4] with W ht hw hW n _ hn hsize
  have hp : 0<W := by omega
  cases n with
  | zero => omega
  | succ n =>
    have hn' : 4≤n+1 := by omega
    filter_upwards [ht n hp hn hsize,joint_mark hp hn'] with z ht hm hz
    exact tableLaw_of_exceptional _ hp hn' hw.pos hH hm (ht hz)

end NHBandPoisson.RevisedRing
