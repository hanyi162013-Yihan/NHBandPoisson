module

public import NHBandPoisson.GaussianPinnedLeftCandidate

/-! The left pin vector of a conditioned matrix decays away from the pin. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ}

theorem lintegral_gaussianPinnedLeftCandidate_le_of_minorMoments
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (a : Site W ℓ) (ha : R a.1 a.1) (x : DeletedSite a)
    (hNeighbors : (minorBlockNeighbors R a.1).card≤2)
    {q : ℝ} (hq : 0<q) (hq' : q≤1/2) (M : ℝ≥0∞)
    (hMinor : ∀ y∈activeMinorSites R a,
      (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z a y x A) ∂μ)≤M) :
    (∫⁻ u, scalarSquarePower (q/2)
      (gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) u.1 z a u.2 x.val)
      ∂μ.prod (Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W))) ≤
        ((3*W:ℕ):ℝ≥0∞) * ((((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ)*M^(1/2 : ℝ)) := by
  let P : BoxEntrySupport W ℓ := fun p ↦ R p.1.1 p.2.1
  let : DecidablePred P := fun _ ↦ inferInstanceAs (Decidable (R _ _))
  let J := AdjacentRowColumns R a
  let Ω := BandMatrix W ℓ × (J → ℂ)
  let ν := Measure.pi (fun _ : J ↦ entryLaw W)
  let ρ := μ.prod ν
  let q' := q/2
  let S := activeMinorSites R a
  let b (y : DeletedSite a) (u : Ω) := gaussianPinnedBoxRowValue P u.1 z a u.2 y.val
  let g (y : DeletedSite a) (u : Ω) := boxMinorGreenEntry z a y x u.1
  have hCard : Fintype.card J≤4*W := by
    have h := card_boxRowColumns_le_of_neighbors R a hNeighbors
    change Fintype.card J≤3*W+1 at h
    omega
  have hb (y : DeletedSite a) : Measurable (b y) := measurable_gaussianPinnedBoxRowValue P z a y.val
  have hg (y : DeletedSite a) : Measurable (g y) := (measurable_boxMinorGreenEntry z a y x).comp measurable_fst
  have hbM (y : DeletedSite a) : (∫⁻ u, scalarSquarePower q (b y u) ∂ρ)≤((35*W:ℕ):ℝ≥0∞) :=
    lintegral_gaussianPinnedBoxRowValue_prod_le μ hW P id z hz a y.val ha id hCard hq hq'
  have hgM (y : DeletedSite a) (hy : y∈S) : (∫⁻ u, scalarSquarePower q (g y u) ∂ρ)≤M := by
    let F (A : BandMatrix W ℓ) := scalarSquarePower q (boxMinorGreenEntry z a y x A)
    have hF : Measurable F := (measurable_scalarSquarePower q).comp (measurable_boxMinorGreenEntry z a y x)
    exact ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp hF).trans_le (hMinor y hy)
  have hTerms (y : DeletedSite a) (hy : y∈S) :
      (∫⁻ u, scalarSquarePower q' (b y u*g y u) ∂ρ)≤
        (((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ)*M^(1/2 : ℝ) :=
    (lintegral_scalarSquarePower_mul_two_le ρ (b y) (g y) (hb y) (hg y) q).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow (hbM y) (by norm_num)) (ENNReal.rpow_le_rpow (hgM y hy) (by norm_num)))
  calc
    _ ≤ ∫⁻ u, ∑ y ∈ S, scalarSquarePower q' (b y u*g y u) ∂ρ := by
      apply lintegral_mono
      intro u
      change scalarSquarePower q' (pinnedLeftFromRow u.1 z a (gaussianPinnedBoxRowValue P u.1 z a u.2) x.val)≤_
      rw [pinnedLeftFromRow_apply,scalarSquarePower_neg]
      change scalarSquarePower q' (∑ y : DeletedSite a, b y u*g y u)≤_
      have hSum : (∑ y : DeletedSite a, b y u*g y u)=∑ y ∈ S, b y u*g y u := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have hn : ¬R a.1 y.val.1 := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        have hn' : ¬P (a,y.val) := hn
        simp only [b,gaussianPinnedBoxRowValue,dite_eq_right hn',zero_mul]
      rw [hSum]
      exact scalarSquarePower_finset_sum_le (by dsimp [q']; positivity) (by dsimp [q']; linarith) S
        (fun y ↦ b y u*g y u)
    _ = ∑ y ∈ S, ∫⁻ u, scalarSquarePower q' (b y u*g y u) ∂ρ :=
      lintegral_finsetSum S (fun y _ ↦ (measurable_scalarSquarePower q').comp ((hb y).mul (hg y)))
    _ ≤ ∑ _y ∈ S, ((((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ)*M^(1/2 : ℝ)) := Finset.sum_le_sum hTerms
    _ = (S.card:ℝ≥0∞)*_ := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast card_activeMinorSites_le R a hNeighbors) _

theorem lintegral_gaussianPinnedLeftCandidate_spatialDecay
    (R : Fin ℓ → Fin ℓ → Prop) [DecidableRel R]
    (μ : Measure (BandMatrix W ℓ)) [IsProbabilityMeasure μ] (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (a x : Site W ℓ) (ha : R a.1 a.1)
    (hNeighbors : (minorBlockNeighbors R a.1).card≤2)
    (d : Fin ℓ → Fin ℓ → ℕ) (hSelf : d a.1 a.1=0)
    (hTriangle : ∀ i j k, d i k≤d i j+d j k)
    (hStep : ∀ y, R a.1 y → d a.1 y≤1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1/2) (hc : 0≤c)
    (hMinor : BoxMinorEntryDecay μ d z a q C c) :
    (∫⁻ u, scalarSquarePower (q/2)
      (gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) u.1 z a u.2 x)
      ∂μ.prod (Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W)))≤
      ENNReal.ofReal (105*max 1 C*Real.exp c*(W:ℝ)^40*Real.exp (-(c/2)*d a.1 x.1/W)) := by
  let ν := Measure.pi (fun _ : AdjacentRowColumns R a ↦ entryLaw W)
  let ρ := μ.prod ν
  let B := max 1 C
  have hB : 1≤B := le_max_left ..
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hExp : 1≤Real.exp c := Real.one_le_exp_iff.mpr hc
  by_cases hx : x=a
  · subst x
    have hOne : scalarSquarePower (q/2) 1=1 := by simp [scalarSquarePower]
    change (∫⁻ u, scalarSquarePower (q/2)
      (gaussianPinnedLeftCandidate (fun p ↦ R p.1.1 p.2.1) u.1 z a u.2 a) ∂ρ)≤_
    simp only [gaussianPinnedLeftCandidate_at_pin,hOne,lintegral_const,measure_univ,
      hSelf,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hBe : 1≤B*Real.exp c := by
      simpa only [one_mul] using mul_le_mul hB hExp zero_le_one hB₀
    have hW40 : 1≤(W:ℝ)^40 := one_le_pow₀ hw
    have hBW : 1≤(B*Real.exp c)*(W:ℝ)^40 := by
      simpa only [one_mul] using mul_le_mul hBe hW40 zero_le_one (by positivity)
    calc
      _ ≤ 105*((B*Real.exp c)*(W:ℝ)^40) := (by norm_num : (1:ℝ)≤105).trans
        ((mul_one (105:ℝ)).symm.trans_le (mul_le_mul_of_nonneg_left hBW (by norm_num)))
      _ = _ := by unfold B; ring
  · let x' : DeletedSite a := ⟨x,hx⟩
    let P := B*Real.exp c*(W:ℝ)^38
    let t := -c*(d a.1 x.1 : ℝ)/W
    let M := ENNReal.ofReal (P*Real.exp t)
    have hP : 1≤P := by
      have hBe : 1≤B*Real.exp c := by
        simpa only [one_mul] using mul_le_mul hB hExp zero_le_one hB₀
      simpa only [one_mul] using mul_le_mul hBe (one_le_pow₀ hw : 1≤(W:ℝ)^38) zero_le_one
        (by positivity)
    have hG (y : DeletedSite a) (hy : y∈activeMinorSites R a) :
        (∫⁻ A, scalarSquarePower q (boxMinorGreenEntry z a y x' A) ∂μ)≤M := by
      have hy' : R a.1 y.val.1 := (Finset.mem_filter.mp hy).2
      have hD : d a.1 x.1≤d y.val.1 x.1+1 := by
        have h := hTriangle a.1 y.val.1 x.1
        have h' := hStep y.val.1 hy'
        omega
      have hE : Real.exp (-c*d y.val.1 x.1/W)≤Real.exp c*Real.exp t :=
        exp_decay_le_of_distance_le_add_one hW hc hD
      refine (hMinor y x').trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (B*(W:ℝ)^38)*(Real.exp c*Real.exp t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hE
            (Real.exp_nonneg _) (by positivity)
        _ = _ := by unfold P; ring
    have h := lintegral_gaussianPinnedLeftCandidate_le_of_minorMoments R μ hW z hz a ha x'
      hNeighbors hq hq' M hG
    have hM : M^(1/2 : ℝ)≤ENNReal.ofReal (P*Real.exp (t/2)) := ofReal_expEnvelope_root_le P t hP
    have hN : (((35*W:ℕ):ℝ≥0∞))^(1/2 : ℝ)≤((35*W:ℕ):ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast (35*W),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (by push_cast; linarith) (by norm_num))
    refine h.trans ((mul_le_mul_right (mul_le_mul' hN hM) _).trans_eq ?_)
    rw [← ENNReal.ofReal_natCast (3*W),← ENNReal.ofReal_natCast (35*W),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have ht : t/2= -(c/2)*d a.1 x.1/W := by unfold t; ring
    rw [ht]
    unfold P B
    push_cast
    ring

end NHBandPoisson
