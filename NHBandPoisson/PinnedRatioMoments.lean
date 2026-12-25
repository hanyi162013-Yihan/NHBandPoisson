module

public import NHBandPoisson.SiteMinorSpatialDecay

/-! Finite sums and Gaussian moments for the pinned resolvent column. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem scalarSquarePower_eq_ofReal_norm_rpow (p : ℝ) (u : ℂ) :
    scalarSquarePower p u = ENNReal.ofReal (‖u‖^(2*p)) := by
  unfold scalarSquarePower
  congr 1
  exact (Real.rpow_natCast_mul (norm_nonneg u) 2 p).symm

theorem measurable_scalarSquarePower (p : ℝ) : Measurable (scalarSquarePower p) :=
  ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp (measurable_norm.pow_const 2))

theorem scalarSquarePower_mul (p : ℝ) (u v : ℂ) :
    scalarSquarePower p (u*v)=scalarSquarePower p u*scalarSquarePower p v := by
  simp only [scalarSquarePower_eq_ofReal_norm_rpow,norm_mul]
  rw [Real.mul_rpow (norm_nonneg u) (norm_nonneg v),
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg u) _)]

theorem scalarSquarePower_rpow (q : ℝ) (u : ℂ) {r : ℝ} (hr : 0≤r) :
    (scalarSquarePower q u)^r=scalarSquarePower (q*r) u := by
  unfold scalarSquarePower
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hr,
    ← Real.rpow_mul (sq_nonneg _)]

theorem scalarSquarePower_root (q : ℝ) (u : ℂ) :
    (scalarSquarePower q u)^(1/2 : ℝ)=scalarSquarePower (q/2) u := by
  rw [scalarSquarePower_rpow q u (by norm_num : (0:ℝ)≤1/2),mul_one_div]

theorem scalarSquarePower_finset_sum_le {I : Type*} {p : ℝ} (hp : 0<p) (hp' : p≤1/2)
    (s : Finset I) (u : I → ℂ) :
    scalarSquarePower p (∑ i ∈ s, u i) ≤ ∑ i ∈ s, scalarSquarePower p (u i) := by
  simp only [scalarSquarePower_eq_ofReal_norm_rpow]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal
    ((Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s u) (by positivity)).trans
      (real_finset_sum_rpow_le s (fun i ↦ ‖u i‖) (fun _ _ ↦ norm_nonneg _) (by positivity) (by linarith)))

theorem lintegral_supportedBoxEntry_squarePower_le (P : BoxEntrySupport W ℓ) [DecidablePred P]
    (hW : 0<W) (a b : Site W ℓ) (hP : ∀ i j : Fin W, P ((a.1,i),(b.1,j)))
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) :
    (∫⁻ A, scalarSquarePower p (A a b) ∂supportedBoxLaw P)≤ENNReal.ofReal (2*(W:ℝ)) := by
  have : IsProbabilityMeasure (supportedBoxLaw P) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_assembleSupportedBox P).measurable.aemeasurable).mpr inferInstance
  refine (lintegral_mono fun A ↦ scalarSquarePower_le_squareMassPower hp (extractBlock A a.1 b.1) a.2 b.2).trans ?_
  simpa only [mul_one,one_mul,lintegral_const,measure_univ] using
    lintegral_supportedBoxBond_weighted_le P hW a.1 b.1 hP hp hp' (fun _ ↦ 1) measurable_const
      (fun _ _ _ ↦ rfl)

theorem pinnedRowCandidate_apply_eq_sum (A : BandMatrix W ℓ) (z : ℂ) (a : Site W ℓ) (x : DeletedSite a) :
    pinnedRowCandidate A z a x.val =
      -(∑ y : DeletedSite a, (principalMinor (shiftedBandMatrix A z) a)⁻¹ x y * A y.val a) := by
  unfold pinnedRowCandidate
  simp only [Pi.add_apply,Pi.single_eq_of_ne x.property,extendAtZero_at_retained,zero_add,
    Pi.neg_apply,Matrix.mulVec, dotProduct]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro y _
  simp [shiftedBandMatrix,y.property]

theorem resolvent_entry_div_diagonal_eq_pinnedRowCandidate (A : BandMatrix W ℓ) (z : ℂ)
    (a x : Site W ℓ) (hB : (principalMinor (shiftedBandMatrix A z) a).det≠0)
    (hA : (shiftedBandMatrix A z).det≠0) :
    (shiftedBandMatrix A z)⁻¹ x a / (shiftedBandMatrix A z)⁻¹ a a = pinnedRowCandidate A z a x := by
  have h := pinnedRowCandidate_eq_residual_smul_resolventColumn A z a hB hA
  have hRes : pinnedRowResidual A z a≠0 := by
    intro h0
    have hpin := congrFun h a
    simp [h0] at hpin
  have hX := congrFun (resolventColumn_eq_inv_residual_smul_candidate A z a hB hA) x
  rw [resolventDiag_eq_inv_residual A z a hB hA]
  change (shiftedBandMatrix A z)⁻¹ x a = (pinnedRowResidual A z a)⁻¹ * pinnedRowCandidate A z a x at hX
  rw [hX, mul_comm, mul_div_cancel_right₀ _ (inv_ne_zero hRes)]

def activeMinorSites (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (a : Site W ℓ) :
    Finset (DeletedSite a) := Finset.univ.filter fun y ↦ R a.1 y.val.1

theorem card_activeMinorSites_le (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R] (a : Site W ℓ)
    (hCard : (minorBlockNeighbors R a.1).card≤2) : (activeMinorSites R a).card≤3*W := by
  let e : DeletedSite a ↪ Site W ℓ := Function.Embedding.subtype _
  let f : DeletedBlock a.1 ↪ Fin ℓ := Function.Embedding.subtype _
  let s := minorBlockNeighbors R a.1
  let t := insert a.1 (s.map f)
  have hs : s.card≤2 := hCard
  have ht : t.card≤3 := by
    calc
      _ ≤ (s.map f).card+1 := Finset.card_insert_le ..
      _ = s.card+1 := by rw [Finset.card_map]
      _ ≤ 3 := by omega
  have hSub : (activeMinorSites R a).map e ⊆ t ×ˢ (Finset.univ : Finset (Fin W)) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
    change y.val.1∈t
    by_cases h : y.val.1=a.1
    · exact Finset.mem_insert.mpr (Or.inl h)
    · change y ∈ Finset.univ.filter (fun v : DeletedSite a ↦ R a.1 v.val.1) at hy
      have hR : R a.1 y.val.1 := (Finset.mem_filter.mp hy).2
      let b : DeletedBlock a.1 := ⟨y.val.1,h⟩
      have hb : b∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨b,hb,rfl⟩))
  calc
    _ = ((activeMinorSites R a).map e).card := (Finset.card_map e).symm
    _ ≤ (t ×ˢ (Finset.univ : Finset (Fin W))).card := Finset.card_le_card hSub
    _ = t.card*W := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ht

end NHBandPoisson
