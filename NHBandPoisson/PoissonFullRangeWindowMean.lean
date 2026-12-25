module

public import NHBandPoisson.PoissonNearFirstMoment
public import NHBandPoisson.PoissonUnfoldedRingWindowMean
public import NHBandPoisson.NaturallyUnfoldedBorelCountVariation

/-! Uniform one-point convergence for the new range. The estimate holds
simultaneously on every Borel subwindow of a fixed microscopic disk, so it
also controls first moments when the normalization depends on the center. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem poissonFullRange_unfoldedDensity
    (hOne : PoissonNearOnePoint) (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {W L : ℕ→ℕ} (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {R : ℝ} (hR : 0≤R) :
    TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ unfoldedRingDensity (W n) (L n) p.1 p.2)
      (fun _ ↦ 1) atTop (bulk δ×ˢclosedBall (0:ℂ) R) := by
  classical
  have hb := tendsto_poissonAspectRoot hW hL h
  have hl := tendsto_length_of_poissonAspectRoot hW hb
  have hN : Tendsto (fun n ↦ W n*L n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ (hW n)) hl
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let bad n := 4≤L n ∧ ∃ p∈bulk δ×ˢclosedBall (0:ℂ) R,
    ε≤dist (1:ℝ) (unfoldedRingDensity (W n) (L n) p.1 p.2)
  let near n := poissonAspectRoot (W n) (L n)^3≤(W n:ℝ)
  by_contra hFail
  have hBad : ∃ᶠ n in atTop,(bad n ∧ near n) ∨ (bad n ∧ ¬near n) := by
    apply ((not_eventually.mp hFail).and_eventually (hl.eventually_ge_atTop 4)).mono
    rintro n ⟨hn,h₄⟩
    push Not at hn
    exact (em (near n)).imp (fun he ↦ ⟨⟨h₄,hn⟩,he⟩) (fun he ↦ ⟨⟨h₄,hn⟩,he⟩)
  rcases frequently_or_distrib.mp hBad with h₁ | h₂
  · obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently h₁
    have hn (n : ℕ) : poissonAspectRoot ((W ∘ φ) n) ((L ∘ φ) n)^3≤((W ∘ φ) n:ℝ) := (hh n).2
    have hGrow := tendsto_width_of_poissonAspectRoot_near (hb.comp hφ) hn
    have hFin := hOne (δ/2) (by positivity) (by linarith) (W ∘ φ) (L ∘ φ)
      (fun n ↦ hW (φ n)) (fun n ↦ (hh n).1.1) hGrow (hb.comp hφ) hn
    have hInf := tendstoUniformlyOn_bulkDensity_of_growingWidthRate hRate hδ hδ'
    have hTop : Tendsto (fun n ↦ Real.sqrt (c*((W (φ n)*L (φ n):ℕ):ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp (hN.comp hφ)).const_mul_atTop hc)
    have hη : 0<ε*c/2 := by positivity
    obtain ⟨n,hf,hi,ht⟩ := ((Metric.tendstoUniformlyOn_iff.mp hFin _ hη).and
      ((hGrow.eventually (Metric.tendstoUniformlyOn_iff.mp hInf _ hη)).and
        (hTop.eventually_ge_atTop (8*R/δ)))).exists
    obtain ⟨⟨z,u⟩,⟨hz,hu⟩,he⟩ := (hh n).1.2
    let ν := bulkMeanDensityLimit (W (φ n)) z
    let N : ℝ := ((W (φ n)*L (φ n):ℕ):ℝ)
    let s := Real.sqrt (N*ν)
    have hν : c≤ν := hLower _ (hW (φ n)) _ hz
    have hν₀ := hc.trans_le hν
    have hNr : 0<N := by unfold N; exact_mod_cast Nat.mul_pos (hW (φ n)) (hL (φ n))
    have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hNr hν₀)
    have hsBig : 8*R/δ≤s := ht.trans (Real.sqrt_le_sqrt (by
      rw [mul_comm c]; exact mul_le_mul_of_nonneg_left hν hNr.le))
    have hGeo : (‖(0:ℂ)‖+R)/s≤δ/8 := by
      simp only [norm_zero,zero_add]
      apply (div_le_iff₀ hs).mpr
      linarith [(div_le_iff₀ hδ).mp hsBig]
    have hu' : z+u/(s:ℂ)∈bulk (δ/2) := by
      apply unfolded_closedBall_subset_bulk hδ hδ'.le hs hz hGeo
      rw [mem_closedBall,dist_zero_right] at hu
      simpa only [zero_div,add_zero,mem_closedBall,dist_eq_norm,add_sub_cancel_left,
        norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using div_le_div_of_nonneg_right hu hs.le
    let d := (finiteRingDensity (W (φ n)) (L (φ n)) (z+u/(s:ℂ))).toReal
    have hf' : dist Real.pi⁻¹ d<ε*c/2 := hf _ hu'
    have hi' : dist Real.pi⁻¹ ν<ε*c/2 := hi _ hz
    have hclose : |d-ν|<ε*c := by
      rw [← Real.dist_eq]
      linarith [dist_triangle_left d ν Real.pi⁻¹]
    apply (not_lt_of_ge he)
    change dist (1:ℝ) (d/ν)<ε
    rw [dist_comm,Real.dist_eq,div_sub_one hν₀.ne',abs_div,abs_of_pos hν₀]
    exact (div_lt_iff₀ hν₀).mpr (hclose.trans_le (mul_le_mul_of_nonneg_left hν hε.le))
  · obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently h₂
    have hs := tendsto_oldPoissonScale_of_far (W:=W ∘ φ) (L:=L ∘ φ)
      (fun n ↦ hW (φ n)) (fun n ↦ hL (φ n)) (hN.comp hφ) (fun n ↦ (hh n).2)
    obtain ⟨C,hC,B,hB,_,_,_,hUpper,_⟩ := exists_poissonDensityAndMultipleHitEstimates hδ hδ'
    have hD := poisson_unfoldedRingDensity_tendstoUniformlyOn hδ hδ' hc hC hB
      hLower hUpper (W ∘ φ) (L ∘ φ) (fun n ↦ hW (φ n)) (fun n ↦ (hh n).1.1) (hN.comp hφ) hs hR
    obtain ⟨n,hg⟩ := (Metric.tendstoUniformlyOn_iff.mp hD ε hε).exists
    obtain ⟨p,hp,hbad⟩ := (hh n).1.2
    exact (not_lt_of_ge hbad) (hg p hp)

theorem poissonFullRange_unfoldedWindowMean
    (hOne : PoissonNearOnePoint) (hRate : GrowingWidthBulkDensityRate bulkMeanDensityLimit)
    {δ c : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hc : 0<c)
    (hLower : ∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z)
    {W L : ℕ→ℕ} (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {R ε : ℝ} (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ z∈bulk δ,∀ U : Set ℂ,MeasurableSet U→U⊆closedBall (0:ℂ) R →
      let s := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) z)
      |(∫ A : BandMatrix (W n) (L n),(scaledBandWindowCount s z U A:ℝ)
          ∂matrixLaw (W n) (L n))-volume.real U|<ε := by
  have hD := poissonFullRange_unfoldedDensity hOne hRate hδ hδ' hc hLower hW hL h hR
  let η := ε/(volume.real (closedBall (0:ℂ) R)+1)
  have hη : 0<η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD η hη] with n hn z hz U hU hSub
  have hν := hc.trans_le (hLower _ (hW n) z hz)
  have hd : Continuous (unfoldedRingDensity (W n) (L n) z) := by
    unfold unfoldedRingDensity
    exact ((continuous_finiteRingDensity_toReal (hW n) (hL n)).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  dsimp only
  rw [integral_unfoldedRingWindowCount_eq_density (hW n) (hL n) z hν hU]
  apply abs_integral_density_sub_area_lt hd hε hU hSub
  intro u hu
  have he := hn (z,u) (show (z,u)∈bulk δ×ˢclosedBall (0:ℂ) R from ⟨hz,hu⟩)
  rw [dist_comm,Real.dist_eq] at he
  exact he.le

end NHBandPoisson
