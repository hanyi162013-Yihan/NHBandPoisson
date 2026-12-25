module

public import NHBandPoisson.ExpandedPoissonRows
public import NHBandPoisson.ExpandedPoissonTransfer

/-! The marked shift in (7.4). Its exponential has expectation exactly one
against M. Consequently the shift itself has an exponential tail against U
for all positive widths, with no dependence on the length scale. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson.ExpandedPoisson

variable {W n : ℕ}

def shift (z : ℂ) (p : Marked W n) : ℝ := ‖z‖^2 / poissonProbeVariance p.2 p.1 z

theorem measurable_shift (z : ℂ) : Measurable (shift (W:=W) (n:=n) z) := by
  refine measurable_from_prod_countable_left fun i ↦ ?_
  have hm : Measurable (fun X : BandMatrix W n ↦ (X,z)) := measurable_id.prodMk measurable_const
  have h := (measurable_gaussianRowSpectralVariance (probeOpenVariance W) i
    (probeOpenEmbedding i)).comp hm
  simp only [Function.comp_def,probeOpenEmbedding,probeOpenVariance] at h
  simp only [shift,poissonProbeVariance]
  exact measurable_const.div h

theorem shift_refresh (i : Site W n) (z : ℂ) (x : probeOpenExterior i)
    (y : OpenRowColumns i → ℂ) :
    shift z (probeOpenMatrix i x y,i) = probeOpenShift i z x := by
  rw [shift,probeOpenShift,probeShiftCost,probeGaussianScale_sq]
  exact congrArg (fun v ↦ ‖z‖^2/v) (gaussianRowSpectralVariance_addGaussianRow _
    (probeOpenBase i x) z i (probeOpenEmbedding i) y)

theorem M_row_exp (hW : 0<W) (hn : 0<n) (i j : Site W n) (z : ℂ) :
    ((W*n:ℕ):ℝ≥0∞) * (∫⁻ p in {p | p.2 = i}, ENNReal.ofReal (Real.exp (shift z p)) ∂M j z) = 1 := by
  let H (q : ℂ × BandMatrix W n) := ENNReal.ofReal (Real.exp (shift z (q.2,i)))
  have hH : Measurable H :=
    ((measurable_shift z).comp (measurable_snd.prodMk measurable_const)).exp.ennreal_ofReal
  have hs : MeasurableSet {p : Marked W n | p.2 = i} :=
    measurable_snd (measurableSet_singleton i)
  have he : (∫⁻ p in {p | p.2 = i}, ENNReal.ofReal (Real.exp (shift z p)) ∂M j z) =
      ∫⁻ p in {p | p.2 = i}, H (z,p.1) ∂M j z := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with p hp
    change p.2 = i at hp
    unfold H
    rw [← hp]
  rw [he,equation_7_2 hW hn i j z hH]
  simp only [H,shift_refresh,lintegral_const,measure_univ,mul_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,ENNReal.ofReal_one]

theorem M_exp (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (shift z p)) ∂M j z) = 1 := by
  let E (i : Site W n) := {p : Marked W n | p.2 = i}
  have hs (i : Site W n) : MeasurableSet (E i) := measurable_snd (measurableSet_singleton i)
  have hu : ⋃ i, E i = univ := Set.eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨p.2,rfl⟩
  have hd : Pairwise (fun i k ↦ Disjoint (E i) (E k)) := fun i k hik ↦
    Set.disjoint_left.mpr fun p hi hk ↦ hik ((show p.2 = i from hi).symm.trans hk)
  have h0 : ((W*n:ℕ):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.mul_pos hW hn).ne'
  apply (ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _)).mp
  have h := lintegral_iUnion (μ:=M j z) hs hd (fun p ↦ ENNReal.ofReal (Real.exp (shift z p)))
  rw [hu,setLIntegral_univ,tsum_fintype] at h
  rw [h,Finset.mul_sum]
  simp only [E,M_row_exp hW hn,Finset.sum_const,Finset.card_univ,card_site,nsmul_eq_mul]

theorem M_shift_tail (hW : 0<W) (hn : 0<n) (j : Site W n) (z : ℂ) (t : ℝ) :
    M j z {p | t ≤ shift z p} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hf : Measurable (fun p : Marked W n ↦ ENNReal.ofReal (Real.exp (shift z p))) :=
    (measurable_shift z).exp.ennreal_ofReal
  have h := meas_ge_le_lintegral_div (μ:=M j z) hf.aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne' ENNReal.ofReal_ne_top
  rw [M_exp hW hn,one_div,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg] at h
  exact (measure_mono (fun p hp ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hp))).trans h

theorem U_shift_tail {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∃ R : ℕ, 0<R ∧ ∀ W n : ℕ, 0<W → R≤n → ∀ z∈bulk δ,
      ∀ j : Site W n, ∀ t : ℝ, U j z {p | t ≤ shift z p} ≤ ENNReal.ofReal (C * Real.exp (-t/2)) := by
  obtain ⟨C,hC,R,hR,h⟩ := equation_7_1 hδ hδ'
  refine ⟨C,hC,R,hR,?_⟩
  intro W n hw hn z hz j t
  refine (h W n hw hn z hz j).2.1 _ |>.trans ?_
  rw [ENNReal.ofReal_mul hC.le,show -t/2 = -t*(1/2) by ring,Real.exp_mul,
    ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num)]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (M_shift_tail hw (hR.trans_le hn) j z t)
    (by norm_num)) _

end NHBandPoisson.ExpandedPoisson
