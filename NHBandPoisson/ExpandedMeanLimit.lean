module

public import NHBandPoisson.ExpandedMeanDensity
public import NHBandPoisson.BulkMeanDensityLimit

/-! The limit in Definition 1.1 of BandColumn_expanded, indexed by the
number m of sites along multiples of W. We use the continuous version
of the density determined by the finite expected counts. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

variable {W m : ℕ} {δ : ℝ} {z : ℂ}

/-- The first identity of (1.1) in site units, with exactly m eigenvalues. -/
theorem expanded_mean_density_sites (hW : 0 < W) (hm : 0 < m) (hd : W ∣ m)
    {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ A, (eigenvalueCountIn A U : ℝ) ∂matrixLaw W (m/W)) =
      (m:ℝ) * ∫ z in U, (finiteRingDensity W (m/W) z).toReal := by
  have hL : 0 < m/W := Nat.div_pos (Nat.le_of_dvd hm hd) hW
  rw [expanded_mean_density hW hL hU,Nat.mul_div_cancel' hd]

/-- The divisibility condition leaves arbitrarily large admissible sizes. -/
theorem expanded_mean_sites_neBot (hW : 0 < W) :
    (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}).NeBot := by
  have h : Tendsto (fun L : ℕ ↦ W*L) atTop (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) :=
    tendsto_inf.mpr ⟨tendsto_atTop_mono (fun L ↦ Nat.le_mul_of_pos_left L hW) tendsto_id,
      tendsto_principal.mpr (.of_forall fun L ↦ dvd_mul_right W L)⟩
  exact h.neBot

/-- Uniform convergence over the entire bulk disk as m grows through
multiples of W. No monotonicity or restriction on their spacing is needed. -/
theorem expanded_mean_limit_uniform (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) :
    TendstoUniformlyOn (fun m z ↦ (finiteRingDensity W (m/W) z).toReal)
      (bulkMeanDensityLimit W) (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (bulk δ) := by
  have h := isBulkMeanDensity_bulkMeanDensityLimit W hW δ hδ hδ'
  intro u hu
  exact (tendsto_inf_left (Nat.tendsto_div_const_atTop hW.ne')).eventually (h u hu)

/-- Equation (1.1), second identity. -/
theorem expanded_mean_limit (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) (hz : z ∈ bulk δ) :
    Tendsto (fun m ↦ (finiteRingDensity W (m/W) z).toReal)
      (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (𝓝 (bulkMeanDensityLimit W z)) :=
  (expanded_mean_limit_uniform hW hδ hδ').tendsto_at hz

theorem expanded_mean_limit_eq (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) (hz : z ∈ bulk δ) :
    bulkMeanDensityLimit W z = limUnder (atTop ⊓ 𝓟 {m : ℕ | W ∣ m})
      (fun m ↦ (finiteRingDensity W (m/W) z).toReal) := by
  have := expanded_mean_sites_neBot hW
  exact (expanded_mean_limit hW hδ hδ' hz).limUnder_eq.symm

/-- The uniform finite-size bound written in terms of the total number
of sites. Both constants are independent of W and m. -/
theorem exists_expanded_mean_limit_rate (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ c > 0, ∀ W m : ℕ, 0 < W → W ∣ m → 6*W ≤ m → ∀ z ∈ bulk δ,
      |(finiteRingDensity W (m/W) z).toReal - bulkMeanDensityLimit W z| ≤
        C * (W:ℝ)^636 * Real.exp (-c * (m:ℝ) / (W:ℝ)^2) := by
  obtain ⟨C,hC,c,hc,hr⟩ := exists_bulkMeanDensityLimit_rate hδ hδ'
  refine ⟨C,hC,c,hc,?_⟩
  intro W m hW hd hm z hz
  have hsize : (W:ℝ) * ((m/W:ℕ):ℝ) = (m:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hd
  have he : -c * ((m/W:ℕ):ℝ) / W = -c * (m:ℝ) / (W:ℝ)^2 := by
    field_simp
    linear_combination -hsize
  rw [← he]
  exact hr W hW (m/W) ((Nat.le_div_iff_mul_le hW).mpr hm) z hz

/-- Arbitrary continuous choices satisfying the count formula for
admissible rings. The values at other sizes play no role. -/
def IsContinuousRingDensityFamily (W : ℕ) (f : ℕ → ℂ → ℝ) : Prop :=
  ∀ m : ℕ, W ∣ m → 4*W ≤ m → Continuous (f m) ∧ ∀ U : Set ℂ, MeasurableSet U →
    (∫ A, (eigenvalueCountIn A U : ℝ) ∂matrixLaw W (m/W)) = (m:ℝ) * ∫ z in U, f m z

theorem isContinuousRingDensityFamily_finiteRingDensity (hW : 0 < W) :
    IsContinuousRingDensityFamily W (fun m z ↦ (finiteRingDensity W (m/W) z).toReal) := by
  intro m hd hm
  have hL : 4 ≤ m/W := (Nat.le_div_iff_mul_le hW).mpr hm
  exact ⟨continuous_finiteRingDensity_toReal hW (by omega),
    fun _ ↦ expanded_mean_density_sites hW (by omega) hd⟩

variable {f : ℕ → ℂ → ℝ}

theorem IsContinuousRingDensityFamily.eq_finite (hf : IsContinuousRingDensityFamily W f)
    (hW : 0 < W) (hd : W ∣ m) (hm : 4*W ≤ m) :
    f m = fun z ↦ (finiteRingDensity W (m/W) z).toReal := by
  have hL : 4 ≤ m/W := (Nat.le_div_iff_mul_le hW).mpr hm
  obtain ⟨hC,hE⟩ := hf m hd hm
  apply (expanded_mean_density_iff_of_continuous hW (by omega : 0 < m/W) hC).mp
  unfold IsRingMeanDensity
  rw [Nat.mul_div_cancel' hd]
  exact hE

theorem IsContinuousRingDensityFamily.tendstoUniformlyOn (hf : IsContinuousRingDensityFamily W f)
    (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) :
    TendstoUniformlyOn f (bulkMeanDensityLimit W) (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (bulk δ) := by
  apply (expanded_mean_limit_uniform hW hδ hδ').congr
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (4*W)] with m hm hd
  exact fun _ _ ↦ congrFun (hf.eq_finite hW hd hm).symm _

theorem IsContinuousRingDensityFamily.limit_iff (hf : IsContinuousRingDensityFamily W f)
    (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) (hz : z ∈ bulk δ) (y : ℝ) :
    Tendsto (fun m ↦ f m z) (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) (𝓝 y) ↔ y = bulkMeanDensityLimit W z := by
  have := expanded_mean_sites_neBot hW
  have h := (hf.tendstoUniformlyOn hW hδ hδ').tendsto_at hz
  exact ⟨fun hy ↦ tendsto_nhds_unique hy h,fun he ↦ he.symm ▸ h⟩

theorem IsContinuousRingDensityFamily.uniform_along (hf : IsContinuousRingDensityFamily W f)
    (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1) {ι : Type*} {p : Filter ι}
    {M : ι → ℕ} (hM : Tendsto M p atTop) (hd : ∀ᶠ i in p, W ∣ M i) :
    TendstoUniformlyOn (fun i ↦ f (M i)) (bulkMeanDensityLimit W) p (bulk δ) := by
  have hg : Tendsto M p (atTop ⊓ 𝓟 {m : ℕ | W ∣ m}) :=
    tendsto_inf.mpr ⟨hM,tendsto_principal.mpr hd⟩
  exact fun u hu ↦ hg.eventually (hf.tendstoUniformlyOn hW hδ hδ' u hu)

end NHBandPoisson
