module

public import NHBandPoisson.TheoremOneOneVanishingError

/-! Theorem 1.5 of BandColumn_expanded. The two claims concern all unit
bulk eigenvectors of a single matrix simultaneously. We express the
left equation in row coordinates and the mass comparison at scale W/N.
The earlier delocalization proof supplies deterministic vanishing errors. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Matrix Topology ENNReal

namespace NHBandPoisson

variable {W L : ℕ}

/-- A property of every normalized right or left eigenvector in the bulk.
The normalization uses the squared Euclidean norm. -/
def allBulkVectors (δ : ℝ) (P : BandVector W L → Prop) : Set (BandMatrix W L) :=
  {A | ∀ z ∈ bulk δ, ∀ v : BandVector W L, totalMass v = 1 →
    (A *ᵥ v = z • v ∨ star v ᵥ* A = z • star v) → P v}

theorem allBulkVectors_eq_compl_bad (δ t : ℝ) (P : BandVector W L → Prop)
    (f : BandVector W L → ℝ) (h : ∀ v, P v ↔ f v ≤ t) :
    allBulkVectors δ P = (bad δ f t)ᶜ := by
  ext A
  rw [mem_compl_iff,mem_bad_iff]
  constructor
  · rintro hA ⟨z,hz,v,hv,he,ht⟩
    rw [leftEigenpair_iff_row] at he
    exact ht.not_ge ((h v).mp (hA z hz v hv he))
  · intro hA z hz v hv he
    rw [← leftEigenpair_iff_row] at he
    exact (h v).mpr (le_of_not_gt fun ht ↦ hA ⟨z,hz,v,hv,he,ht⟩)

theorem allBulkVectors_probability {δ t D : ℝ} {f : BandVector W L → ℝ}
    (hf : Continuous f) (P : BandVector W L → Prop) (h : ∀ v, P v ↔ f v ≤ t)
    (hb : matrixLaw W L (bad δ f t) ≤ ENNReal.ofReal (((W*L:ℕ):ℝ)^(-D))) :
    MeasurableSet (allBulkVectors δ P) ∧
      1 - ((W*L:ℕ):ℝ)^(-D) ≤ (matrixLaw W L).real (allBulkVectors δ P) := by
  rw [allBulkVectors_eq_compl_bad δ t P f h]
  have hm := measurableSet_bad (δ:=δ) (t:=t) hf
  refine ⟨hm.compl,?_⟩
  rw [measureReal_compl hm,probReal_univ]
  exact sub_le_sub_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))) _

theorem relativeBlockError_iff_width (hW : 0 < W) (hL : 0 < L) (v : BandVector W L)
    {ε : ℝ} (hε : 0 ≤ ε) :
    relativeBlockError v ≤ ε ↔
      ∀ j, |blockMass v j - W / ((W*L:ℕ):ℝ)| ≤ ε * (W / ((W*L:ℕ):ℝ)) := by
  have hL' : (0:ℝ) < L := by positivity
  have hw : W / ((W*L:ℕ):ℝ) = 1 / (L:ℝ) := by
    rw [Nat.cast_mul]
    field_simp
  rw [relativeBlockError_le_iff hε,hw]
  apply forall_congr'
  intro j
  symm
  rw [← mul_le_mul_iff_right₀ hL',← abs_of_pos hL' (a:=(L:ℝ)),
    ← abs_mul,abs_of_pos hL',mul_sub,mul_one_div_cancel hL'.ne',mul_left_comm,
    mul_one_div_cancel hL'.ne',mul_one]

/-- Both estimates are uniform over all sites or blocks and all bulk
eigenpairs. In the second regime the coordinate estimate and the mass
estimate hold on the same event and with a common vanishing tolerance. -/
def ExpandedTheorem1_5 : Prop :=
  ∀ (W L : ℕ → ℕ) (δ D : ℝ), (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
    Tendsto (fun n ↦ W n * L n) atTop atTop → 0 < δ → δ < 1 → 0 < D →
    let N := fun n ↦ ((W n * L n : ℕ) : ℝ)
    (Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt (N n)) atTop atTop →
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let E := allBulkVectors δ (fun v : BandVector (W n) (L n) ↦
            ∀ i, ‖v i‖ ≤ N n ^ (-(1/2:ℝ) + ε n))
          MeasurableSet E ∧ 1 - N n ^ (-D) ≤ (matrixLaw (W n) (L n)).real E) ∧
    (Tendsto (fun n ↦ (W n:ℝ)^2 / (N n * Real.log (N n))) atTop atTop →
      ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let E := allBulkVectors δ (fun v : BandVector (W n) (L n) ↦
            (∀ i, ‖v i‖ ≤ N n ^ (-(1/2:ℝ) + ε n)) ∧
            (∀ j, |blockMass v j - W n / N n| ≤ ε n * (W n / N n)))
          MeasurableSet E ∧ 1 - N n ^ (-D) ≤ (matrixLaw (W n) (L n)).real E)

/-- **Theorem 1.5.** Delocalization in the wide regime and simultaneous
equidistribution of all block masses above the logarithmic threshold. -/
theorem expanded_theorem1_5 : ExpandedTheorem1_5 := by
  intro W L δ D hW hL hN hδ hδ' hD N
  obtain ⟨hSup,hMass⟩ := theorem1_1_vanishingError W L δ D hW hL hN hδ hδ' hD
  constructor
  · intro h
    obtain ⟨ε,hε,hlim,hbad⟩ := hSup h
    refine ⟨ε,hε,hlim,?_⟩
    filter_upwards [hbad] with n hn
    refine allBulkVectors_probability continuous_norm _ ?_ hn
    intro v
    exact (pi_norm_le_iff_of_nonneg (by positivity)).symm
  · intro h
    obtain ⟨ε,hε,hlim,hbad⟩ := hMass h
    refine ⟨ε,hε,hlim,?_⟩
    filter_upwards [hbad] with n hn
    refine allBulkVectors_probability ((continuous_norm.sub continuous_const).max
      (continuous_relativeBlockError.sub continuous_const)) _ ?_ hn
    intro v
    rw [max_le_iff,Pi.sub_apply,Pi.sub_apply,sub_nonpos,sub_nonpos,pi_norm_le_iff_of_nonneg (by positivity),
      relativeBlockError_iff_width (hW n) ((show 0 < 4 by decide).trans_le (hL n)) v (hε n).le]

end NHBandPoisson
