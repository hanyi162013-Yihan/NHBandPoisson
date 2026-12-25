module

public import NHBandPoisson.RevisedOpenMajorant

/-! Every discarded table is tested by a positive functional. This lets
the coefficientwise column comparison be used on a joint bad event
in the profile, forced counts and transverse cells. -/

@[expose] public noncomputable section

open MeasureTheory Filter Finset MvPolynomial
open NHBandPoisson.RevisedRing NHBandPoisson.ColumnPoly
open scoped Topology

namespace NHBandPoisson.RevisedOpen

variable {k W n : ℕ} {θ T H r : ℝ} {z : ℂ} {A : Finset (Fin (n+1))}
  {s : Set (Position n)} {R : Fin (n+1) → ℝ}

def excluded (W : ℕ) (R : Fin (n+1) → ℝ) (s : Set (Position n))
    (ω : Position n) (B : Table (Fin (n+1))) :=
  1-s.indicator (fun v ↦ sharp OpenAdjacent (raw W v).m R B) ω

theorem excluded_nonneg (ω : Position n) (B : Table (Fin (n+1))) :
    0≤excluded W R s ω B := by
  by_cases h : ω∈s
  · rw [excluded,Set.indicator_of_mem h]
    unfold sharp
    split <;> simp
  · simp [excluded,h]

theorem discarded_eq (ω : Position n) (j : Insertion n) :
    discarded W A R j s ω=weighted W A j (excluded W R s) ω := by
  by_cases h : ω∈s
  · rw [discarded,Set.indicator_of_mem h]
    unfold inside uncut weighted
    rw [(poly W A j ω).as_sum,map_sum,map_sum,map_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [on_monomial,← mul_sub,mass,← sum_sub_distrib,excluded,Set.indicator_of_mem h]
  · have he : excluded W R s ω=fun _ ↦ 1 := by funext B; simp [excluded,h]
    simp [discarded,h,uncut,weighted,he]

theorem weighted_majorant {ω : Position n} (hμ : ∀ i,0<ω.2.1 i)
    {χ : Position n → Table (Fin (n+1)) → ℝ} (hc : ∀ B,0≤χ ω B) :
    weighted W A none χ ω ≤ (n+1:ℝ)*(3*W)*∑ i,weighted W A (some i) χ ω := by
  let f := raw W ω
  let L := functional OpenAdjacent f.a (fun i ↦ f.a i-1) (χ ω)
  have hm : Model f := physical_model hμ
  have hp : Nonneg (C ((n+1:ℝ)*(3*f.W))*(∑ i,f.markedPoly i)-f.spectralPoly A) := by
    intro d
    rw [coeff_sub]
    exact sub_nonneg.mpr (hm.spectral_majorant A d)
  have he : 0≤L _ := functional_nonneg hc hp
  rw [map_sub,sub_nonneg,functional_C_mul,map_sum] at he
  exact he

theorem discarded_majorant {ω : Position n} (hμ : ∀ i,0<ω.2.1 i) :
    discarded W A R none s ω ≤ (n+1:ℝ)*(3*W)*∑ i,discarded W A R (some i) s ω := by
  simp_rw [discarded_eq]
  exact weighted_majorant hμ (excluded_nonneg _)

theorem loss_integrable (hn : 0<n) (hr : 0<r) (j : Insertion n) :
    Integrable (discarded (k+1) A (threshold (k+1) θ T) j (retained (k+1) n θ T))
      (countMeasure k n z r) := by
  have hu : Integrable (uncut (k+1) A j) (countMeasure k n z r) := by
    cases j with
    | none => exact ((exactCounts k hn A).spectral hn hr).1
    | some i => exact ((exactCounts k hn A).mark hn hr i).1
  exact (discard_integral (by decide : 0<1) countMeasure_pos hu measurableSet_retained).1

theorem loss_majorant (hn : 0<n) (hr : 0<r) :
    loss k n A θ T z r none ≤ (n+1:ℝ)*(3*(k+1:ℕ))*∑ i,loss k n A θ T z r (some i) := by
  unfold loss
  rw [← integral_finsetSum _ (fun i _ ↦ loss_integrable hn hr _),← integral_const_mul]
  exact integral_mono_ae (loss_integrable hn hr _)
    ((integrable_finsetSum _ (fun i _ ↦ loss_integrable hn hr _)).const_mul _)
    (countMeasure_pos.mono fun _ h ↦ discarded_majorant h)

theorem tailBounds_of_marks (hn : 0<n) (hsize : n+1≤(k+1)^2) (hr : 0<r) (hH : 0≤H)
    (h : (∑ i,loss k n A θ T z r (some i))≤H*((k+1:ℕ):ℝ)⁻¹^8) :
    TailBounds k n A θ T (3*H) z r := by
  let w : ℝ := (k+1:ℕ)
  have hw : 1≤w := by unfold w; exact_mod_cast Nat.succ_pos k
  have hw' : 0<w := by linarith
  have hs : (n:ℝ)+1≤w^2 := by unfold w; exact_mod_cast hsize
  have he : w^2*(3*w)*(H*w⁻¹^8)=3*H*w⁻¹^5 := by field_simp
  constructor
  · exact (loss_majorant hn hr).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
          (by positivity)).trans_eq he))
  · have hl : 1≤w^2*(3*w) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw) (by linarith)
    exact h.trans ((le_mul_of_one_le_left (by positivity) hl).trans_eq he)

end NHBandPoisson.RevisedOpen
