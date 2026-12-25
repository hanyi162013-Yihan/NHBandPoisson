module

public import NHBandPoisson.PoissonColumnArcAbsorb
public import NHBandPoisson.PoissonColumnArcPair
public import NHBandPoisson.PoissonColumnArcSource

/-! Section 6.2 immediately after (6.9). The two arcs are taken
on the actual ring and may cross the indexing cut. The absolute bound
also uses the 3/2 moment at the source. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Fin.CommRing Fin.NatCast


/-- Relative and absolute control of the two remote windows at once.
The scale η is chosen so that the relative exponential is η³. -/
theorem poisson_arc_ring_pair {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ B ≥ 1, ∀ᶠ W : ℕ in atTop, ∀ L : ℕ, [NeZero L] →
    W ≤ L → L ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W L, ∀ r : ℕ, 1 ≤ r → 3*r ≤ L →
    let M := fun a ↦ poissonArcMass Adjacent i a w
    let F := fun X ↦ M (i.1 - (r:Fin L)) X + M (i.1 + (r:Fin L)) X
    let η := Real.exp (-d*((r-1:ℕ):ℝ)/W)
    matrixLaw W L {X | 3*η^3*M i.1 X < F X} ≤ ENNReal.ofReal (27*B*(η^3)^3) ∧
    matrixLaw W L {X | 3*η < F X} ≤ ENNReal.ofReal ((27*B+revisedCoreMoment)*η^3) := by
  obtain ⟨d,hd,B,hB,h⟩ := poisson_equation_6_9 hδ hδ'
  refine ⟨d/3,by positivity,B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with W hW hw L hne hL hL' w hz i r hr hr' M F η
  have hp : 0 < η := Real.exp_pos _
  have hp' : η ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))
  have he : η^3 = Real.exp (-d*((r-1:ℕ):ℝ)/W) := by
    unfold η
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ L) :
      PoissonIntervalBound W n hn (Adjacent (ℓ:=L)) w (r-1) (η^3) B := by
    rw [he]
    by_cases hlen : r-1 ≤ n
    · exact (hW L hL hL' w hz n hn hn' (r-1) hlen).2
    · intro A k hk
      have hx := hk k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩)
      omega
  obtain ⟨h₀,h₁⟩ := poisson_arc_pair hr hr' ht i
  have hrel := poisson_arc_absorb (matrixLaw W L) (by positivity : 0 < η^3) hB
    (poissonArcMass_nonneg Adjacent i i.1 w)
    (poissonArcMass_nonneg Adjacent i (i.1 - (r:Fin L)) w)
    (poissonArcMass_nonneg Adjacent i (i.1 + (r:Fin L)) w) h₀ h₁
  exact ⟨hrel,poisson_arc_absolute (matrixLaw W L) hp hp' (zero_le_one.trans hB)
    revisedCoreMoment_pos.le hrel (poisson_arc_source_tail hw i w (by positivity)).2⟩

/-- In particular, with probability at least 1−C exp(−3dr/W), both
normalized window norms together are at most C exp(−dr/W). -/
theorem poisson_arc_ring_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ C > 0, ∃ d > 0, ∀ᶠ W : ℕ in atTop, ∀ L : ℕ, [NeZero L] →
    W ≤ L → L ≤ W^2 → ∀ w ∈ bulk δ, ∀ i : Site W L, ∀ r : ℕ, 1 ≤ r → 3*r ≤ L →
    let M := fun a ↦ poissonArcMass Adjacent i a w
    matrixLaw W L {X | C*Real.exp (-d*(r:ℝ)/W) <
      M (i.1 - (r:Fin L)) X + M (i.1 + (r:Fin L)) X} ≤
      ENNReal.ofReal (C*Real.exp (-(3*d)*(r:ℝ)/W)) := by
  obtain ⟨d,hd,B,hB,h⟩ := poisson_arc_ring_pair hδ hδ'
  let A := 27*B+revisedCoreMoment
  have h₀ := revisedCoreMoment_pos
  have hA : 0 < A := by unfold A; linarith
  let C := max (3*Real.exp d) (A * (Real.exp d)^3)
  refine ⟨C,by unfold C; positivity,d,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with W hW hw L hne hL hL' w hz i r hr hr' M
  let η := Real.exp (-d*((r-1:ℕ):ℝ)/W)
  let u := Real.exp (-d*(r:ℝ)/W)
  have hu : 0 < u := Real.exp_pos _
  have ht : η ≤ Real.exp d * u := by
    have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
    have hwp := zero_lt_one.trans_le hw'
    unfold η u
    rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_sub hr,Nat.cast_one]
    field_simp
    nlinarith
  have h₁ : 3*η ≤ C*u := by
    calc
      _ ≤ 3*(Real.exp d*u) := by gcongr
      _ ≤ C*u := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le
  have h₂ : A*η^3 ≤ C*Real.exp (-(3*d)*(r:ℝ)/W) := by
    have he : Real.exp (-(3*d)*(r:ℝ)/W) = u^3 := by
      unfold u
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he]
    calc
      _ ≤ A*(Real.exp d*u)^3 := by have : 0 < η := Real.exp_pos _; gcongr
      _ ≤ C*u^3 := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine le_trans (measure_mono ?_)
    ((hW L hL hL' w hz i r hr hr').2.trans (ENNReal.ofReal_le_ofReal h₂))
  exact fun X hX ↦ lt_of_le_of_lt h₁ hX

end NHBandPoisson
