module

public import NHBandPoisson.RevisedOpenComparison
public import NHBandPoisson.RevisedRingDensityRate
public import NHBandPoisson.FiniteRingOpenDensityComparison
public import NHBandPoisson.PoissonFullRangeScale

/-! Appendix C.7, open paths. In the range W ≤ n ≤ W² the rate follows
from the radial equation. For longer paths a single cut already gives
uniform approximation by the infinite-volume density. Together these
estimates allow arbitrary n/W tending to infinity. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ}

theorem poissonColumnOnePoint_open : PoissonColumnOnePoint finiteOpenDensity :=
  poissonColumnOnePoint_open_of_active RevisedOpen.openColumnComparison

theorem expandedOpen_uniform_rate (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0, ∀ᶠ W : ℕ in atTop, ∀ n : ℕ,W≤n → n≤W^2 → ∀ z∈bulk δ,
      |(finiteOpenDensity W n z).toReal-Real.pi⁻¹| ≤
        C*(columnEta W+(n:ℝ)⁻¹+Real.sqrt ((W:ℝ)/n)) := by
  obtain ⟨K,hK,h⟩ := openColumnComparison_of_active RevisedOpen.openColumnComparison δ hδ hδ'
  refine ⟨(1+δ⁻¹)*K,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw n hn hn' z hz
  have hη : 0≤columnEta W := Real.sqrt_nonneg _
  rw [mul_assoc]
  exact columnOpen_bound hw (hw.trans hn) hδ (by positivity) (hW n hn hn') z hz

private theorem far_of_square_length {W n : ℕ} (hw : 1≤W) (hn : 4≤n) (h : W^2≤n) :
    ¬poissonAspectRoot W n^3≤(W:ℝ) := by
  let b := poissonAspectRoot W n
  have hw₀ : 0<(W:ℝ) := by exact_mod_cast hw
  have hb : 0<b := poissonAspectRoot_pos hw (by omega)
  have h₁ : (W:ℝ)≤b^2 := by
    rw [show b^2=_ from poissonAspectRoot_sq hw n,le_div_iff₀ hw₀,← sq]
    exact_mod_cast h
  have h₂ : 1<b^2 := by
    rw [show b^2=_ from poissonAspectRoot_sq hw n,lt_div_iff₀ hw₀,one_mul]
    exact_mod_cast (show W<n by nlinarith)
  have h₃ : 1<b := by nlinarith
  exact not_le.mpr (h₁.trans_lt (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) h₃))

theorem expandedOpen_long_paths (hδ : 0<δ) (hδ' : δ<1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ W : ℕ,1≤W → W^2≤n → ∀ z∈bulk δ,
      |(finiteOpenDensity W n z).toReal-bulkMeanDensityLimit W z|<ε := by
  classical
  by_contra h
  have hbad := (not_eventually.mp h).and_eventually (eventually_ge_atTop 4)
  obtain ⟨n,hn,hb⟩ := exists_seq_forall_of_frequently hbad
  have h₄ := fun m ↦ (hb m).2
  have hfail := fun m ↦ (hb m).1
  push Not at hfail
  choose W hW hsize z hz hlarge using hfail
  have hN : Tendsto (fun m ↦ W m*n m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left _ (hW m)) hn
  have hl (m) : 1≤n m := (by decide : 1≤4).trans (h₄ m)
  have hu := singleCutBandwidthScale_of_poisson hN
    (tendsto_oldPoissonScale_of_far hW hl hN fun m ↦ far_of_square_length (hW m) (h₄ m) (hsize m))
  obtain ⟨m,hm⟩ := (finiteOpenDensity_tendstoUniformlyOn_bulkMeanDensityLimit
    hδ hδ' W n hW h₄ hN hu ε hε).exists
  exact (not_lt_of_ge (hlarge m)) (hm _ (hz m))

/-- Uniform open-path approximation at the actual width. The width
may vary between bounded and growing values without a rate assumption. -/
theorem expandedOpen_uniform_approximation (hδ : 0<δ) (hδ' : δ<1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop,∀ W n : ℕ,1≤W → M*W≤n → ∀ z∈bulk δ,
      |(finiteOpenDensity W n z).toReal-bulkMeanDensityLimit W z|<ε := by
  obtain ⟨C,hC,hr⟩ := expandedOpen_uniform_rate hδ hδ'
  have ht := (tendsto_columnDensityRate.const_mul 2).const_mul C
  rw [mul_zero,mul_zero] at ht
  have hs := ((tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).sqrt).const_mul C
  simp only [Function.comp_def,Real.sqrt_zero,mul_zero] at hs
  obtain ⟨L,hL⟩ := eventually_atTop.mp (expandedOpen_long_paths hδ hδ' hε)
  have he : 0<ε/3 := by positivity
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hr.and (eventually_columnLog.and
    ((ht.eventually (gt_mem_nhds he)).and
      ((Metric.tendstoUniformlyOn_iff.mp (expandedBulkDensity_tendstoUniformlyOn hδ hδ')) _ he))))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop K,eventually_ge_atTop L,
    hs.eventually (gt_mem_nhds he)] with M hM hm hL' hsmall W n hw hn z hz
  rcases le_total (W^2) n with h|h
  · exact hL n ((hL'.trans (Nat.le_mul_of_pos_right _ hw)).trans hn) W hw h _ hz
  have hwn : W≤n := (Nat.le_mul_of_pos_left W hM).trans hn
  have hmW : M≤W := by
    rw [sq] at h
    exact Nat.le_of_mul_le_mul_right (hn.trans h) hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hK W (hm.trans hmW)
  have hv := h₄ z hz
  rw [Real.dist_eq] at hv
  have hw₀ : 0<(W:ℝ) := by exact_mod_cast hw
  have hm₀ : 0<(M:ℝ) := by exact_mod_cast hM
  have hn₀ := hw₀.trans_le (Nat.cast_le.mpr hwn)
  have hη := columnEta_le_rate h₂
  have hi := (inv_anti₀ hw₀ (Nat.cast_le.mpr hwn)).trans ((columnInv_le_eta hw h₂).trans hη)
  have hroot : Real.sqrt ((W:ℝ)/n)≤Real.sqrt (M:ℝ)⁻¹ := by
    apply Real.sqrt_le_sqrt
    rw [← one_div,div_le_div_iff₀ hn₀ hm₀,one_mul,mul_comm]
    exact_mod_cast hn
  refine (abs_sub_le _ Real.pi⁻¹ _).trans_lt ?_
  have hb := (h₁ n hwn h _ hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add (show columnEta W+(n:ℝ)⁻¹≤2*columnDensityRate W by linarith) hroot) hC.le)
  change C*Real.sqrt (M:ℝ)⁻¹<ε/3 at hsmall
  linarith only [hb,hsmall,h₃,hv]



theorem expandedOpen_uniform_lower (hδ : 0<δ) (hδ' : δ<1) :
    ∃ c>0,∃ M : ℕ,∀ W n : ℕ,1≤W → M*W≤n → ∀ z∈bulk δ,
      c≤(finiteOpenDensity W n z).toReal := by
  obtain ⟨c,hc,h⟩ := expandedBulkDensity_lower hδ hδ'
  obtain ⟨M,hM⟩ := (expandedOpen_uniform_approximation hδ hδ' (half_pos hc)).exists
  refine ⟨c/2,half_pos hc,M,?_⟩
  intro W n hw hn z hz
  linarith only [h W hw z hz,(abs_lt.mp (hM W n hw hn z hz)).1]

section Sequences

variable {ι : Type*} {l : Filter ι} {W L : ι → ℕ}

theorem expandedOpen_approximation (hδ : 0<δ) (hδ' : δ<1)
    (hw : ∀ᶠ i in l,1≤W i) (hr : Tendsto (fun i ↦ (L i:ℝ)/W i) l atTop)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l,∀ z∈bulk δ,|(finiteOpenDensity (W i) (L i) z).toReal-bulkMeanDensityLimit (W i) z|<ε := by
  obtain ⟨M,hM⟩ := (expandedOpen_uniform_approximation hδ hδ' hε).exists
  filter_upwards [hw,hr.eventually_ge_atTop (M:ℝ)] with i hi hm
  have hwi : 0<(W i:ℝ) := by exact_mod_cast hi
  apply hM _ _ hi
  exact_mod_cast (le_div_iff₀ hwi).mp hm

theorem expandedOpen_unfoldedDensity (hδ : 0<δ) (hδ' : δ<1)
    (hw : ∀ᶠ i in l,1≤W i) (hr : Tendsto (fun i ↦ (L i:ℝ)/W i) l atTop) :
    TendstoUniformlyOn
      (fun i z ↦ (finiteOpenDensity (W i) (L i) z).toReal/bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) l (bulk δ) := by
  obtain ⟨c,hc,h⟩ := expandedBulkDensity_lower hδ hδ'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hw,expandedOpen_approximation hδ hδ' hw hr (mul_pos hε hc)] with i hi hu z hz
  have hp := hc.trans_le (h _ hi z hz)
  rw [dist_comm,Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (hu z hz).trans_le (mul_le_mul_of_nonneg_left (h _ hi z hz) hε.le)

theorem expandedOpen_tendstoUniformlyOn (hδ : 0<δ) (hδ' : δ<1)
    (hw : Tendsto W l atTop) (hr : Tendsto (fun i ↦ (L i:ℝ)/W i) l atTop) :
    TendstoUniformlyOn (fun i z ↦ (finiteOpenDensity (W i) (L i) z).toReal)
      (fun _ ↦ Real.pi⁻¹) l (bulk δ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu := expandedOpen_approximation hδ hδ' (hw.eventually_ge_atTop 1) hr (half_pos hε)
  have hv := hw.eventually ((Metric.tendstoUniformlyOn_iff.mp
    (expandedBulkDensity_tendstoUniformlyOn hδ hδ')) _ (half_pos hε))
  filter_upwards [hu,hv] with i hi hv z hz
  refine (dist_triangle _ (bulkMeanDensityLimit (W i) z) _).trans_lt ?_
  rw [dist_comm (bulkMeanDensityLimit (W i) z),Real.dist_eq (finiteOpenDensity _ _ _).toReal]
  exact (add_lt_add (hv z hz) (hi z hz)).trans_eq (add_halves ε)

end Sequences

theorem expandedOpen_fullRange (hδ : 0<δ) (hδ' : δ<1)
    {W L : ℕ → ℕ} (hw : ∀ i,1≤W i) (hl : ∀ i,1≤L i)
    (hr : Tendsto (fun i ↦ (W i:ℝ)/Real.sqrt ((W i*L i:ℕ):ℝ)) atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun i z ↦ (finiteOpenDensity (W i) (L i) z).toReal/bulkMeanDensityLimit (W i) z)
      (fun _ ↦ 1) atTop (bulk δ) ∧
    (Tendsto W atTop atTop →
      TendstoUniformlyOn (fun i z ↦ (finiteOpenDensity (W i) (L i) z).toReal)
        (fun _ ↦ Real.pi⁻¹) atTop (bulk δ)) := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (tendsto_poissonAspectRoot hw hl hr)
  have ha : Tendsto (fun i ↦ (L i:ℝ)/W i) atTop atTop :=
    h.congr' (Eventually.of_forall fun i ↦ poissonAspectRoot_sq (hw i) (L i))
  exact ⟨expandedOpen_unfoldedDensity hδ hδ' (Eventually.of_forall hw) ha,
    fun hW ↦ expandedOpen_tendstoUniformlyOn hδ hδ' hW ha⟩

end NHBandPoisson
