module

public import NHBandPoisson.PeriodicCutEigenvectorEnvelope
public import NHBandPoisson.PeriodicEigenlineWindowCollarBound
public import NHBandPoisson.SingleCutScale

/-! All periodic bulk eigenvectors in a fixed unfolded window have
polynomially small entries at any bounded family of prescribed cuts. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_cyclicEdgeCollarFraction {a : ℝ} (ha : 0<a) (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n) (hL : ∀ n,4≤L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (E : ∀ n,Finset (Fin (L n))) (M : ℕ) (hM : ∀ n,(E n).card≤M) :
    let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
    Tendsto (fun n ↦ ((cyclicEdgeCollar (E n) (2*poissonCollarBlocks a (W n) (W n*L n))).card:ℝ)/
      (L n:ℝ)) atTop (𝓝 0) := by
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let r n := poissonCollarBlocks a (W n) (W n*L n)
  obtain ⟨_,hR,_⟩ := poissonCollarBlocks_singleCut_scale ha W L hW hL hN
    (singleCutBandwidthScale_of_poisson hN hScale)
  have hT : Tendsto (fun n ↦ ((5*M:ℕ):ℝ)*((r n:ℝ)/(L n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul ((5*M:ℕ):ℝ)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hT
  rw [← mul_div_assoc,← Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_cyclicEdgeCollar_le (E n) (2*r n)).trans
    (calc
      _≤M*(2*(2*r n)+1) := Nat.mul_le_mul_right _ (hM n)
      _≤M*(5*r n) := Nat.mul_le_mul_left _ (by have := poissonCollarBlocks_pos a (W n) (W n*L n); change 0<r n at this; omega)
      _=5*M*r n := by ring)

def cutUnitEigenvectorEntryEvent {W L : ℕ} [NeZero L] (E : Finset (Fin L))
    (U : Set ℂ) (t : ℝ) : Set (BandMatrix W L) :=
  {A | ∀ z∈U,∀ v : BandVector W L,totalMass v=1 →
    (RightEigenpair A z v ∨ LeftEigenpair A z v) →
    ∀ y : Site W L,y.1∈cyclicEdgeCollar E 1 → ‖v y‖≤t}

theorem exists_periodicBulkEigenvectorEnvelope_event {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    ∃ C>0,∃ c>0,∀ W L : ℕ,∀ hW : 0<W,∀ hL : 4≤L,
      let : NeZero (L*W) := ⟨Nat.mul_ne_zero (show L≠0 by omega) hW.ne'⟩
      ∃ E : Set (BandMatrix W L),MeasurableSet E ∧
        matrixLaw W L Eᶜ≤ENNReal.ofReal (C*((W*L:ℕ):ℝ)⁻¹) ∧
        ∀ A∈E,HasBulkEigenvectorEnvelopes cyclicSiteDistance δ
          (Real.exp c*((W*L:ℕ):ℝ)^(390:ℝ)) c A := by
  obtain ⟨C,hC,c,hc,h⟩ := corollary3_7_ring_and_open hδ hδ'
  refine ⟨C,hC,c,hc,?_⟩
  intro W L hW hL
  obtain ⟨m,rfl⟩ : ∃ m : ℕ,L=m+3 := ⟨L-3,by omega⟩
  obtain ⟨E,hE,hProb,hEnv⟩ := (h 1 zero_lt_one).2 W m hW hL (W*(m+3)) le_rfl
  exact ⟨E,hE,by simpa only [neg_one_mul,Real.rpow_neg_one] using hProb,
    by simpa only [show (1+389:ℝ)=390 by norm_num] using hEnv⟩

theorem eventually_periodicCutEnvelope_small (W L : ℕ→ℕ)
    (hW : ∀ n,1≤W n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop) {c K : ℝ} (hc : 0<c) (hK : 0<K) :
    ∃ a>0,∀ᶠ n in atTop,
      let N := W n*L n
      let r := poissonCollarBlocks a (W n) N
      let D := Real.exp c*(N:ℝ)^(390:ℝ)
      D*Real.exp (-c*((r-1:ℕ):ℝ)/(W n:ℝ))≤(N:ℝ)^(-K) ∧
      (N:ℝ)*(D*Real.exp (-c*(r:ℝ)/(W n:ℝ)))^2<3/4 := by
  let a := (390+(K+2))/c
  have ha : 0<a := by dsimp [a]; positivity
  have hEq : c*a=390+(K+2) := by dsimp [a]; field_simp
  refine ⟨a,ha,?_⟩
  have hRN : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hRN.eventually_ge_atTop (Real.exp c),hRN.eventually_ge_atTop 4] with n hExp hFour
  intro N r D
  have hN₀ : 0<(N:ℝ) := by linarith
  have hNₙ : 0<N := by exact_mod_cast hN₀
  have hN₁ : (1:ℝ)≤N := by linarith
  have hW₀ : 0<(W n:ℝ) := by exact_mod_cast hW n
  have hPower : Real.exp c*(N:ℝ)^(-(K+2))≤(N:ℝ)^(-K-1) := by
    calc
      _≤(N:ℝ)*(N:ℝ)^(-(K+2)) := mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg hN₀.le _)
      _=(N:ℝ)^(1:ℝ)*(N:ℝ)^(-(K+2)) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hN₀]; congr 1; ring
  have hh := (envelope_at_poissonCollarBlocks_sub_one_le hEq hc.le (hW n) hNₙ).trans hPower
  refine ⟨hh.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)),?_⟩
  have hDist : -c*(r:ℝ)/(W n:ℝ)≤-c*((r-1:ℕ):ℝ)/(W n:ℝ) := by
    apply div_le_div_of_nonneg_right _ hW₀.le
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.sub_le r 1) (neg_nonpos.mpr hc.le)
  have hTail : D*Real.exp (-c*(r:ℝ)/(W n:ℝ))≤(N:ℝ)^(-K-1) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDist) (by dsimp [D]; positivity)).trans hh
  have hRecip : (N:ℝ)^(-K-1)≤(N:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  calc
    _≤(N:ℝ)*((N:ℝ)⁻¹)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by dsimp [D]; positivity) (hTail.trans hRecip) 2) hN₀.le
    _=(N:ℝ)⁻¹ := by field_simp
    _≤(4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hFour
    _<3/4 := by norm_num

theorem unfolded_preimage_subset_bulk_eventually {δ c : ℝ} (hδ : 0<δ) (hδ' : δ≤1)
    (hc : 0<c) (W L : ℕ→ℕ) (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) (hν : ∀ n,c≤bulkMeanDensityLimit (W n) (z n))
    (R : ℝ) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∀ᶠ n in atTop,
      ((fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' closedBall 0 R)⊆bulk (δ/2) := by
  intro s
  have hN' : Tendsto (fun n ↦ ((W n*L n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hs : Tendsto s atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun n ↦ ?_) (hN'.const_mul_atTop hc))
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left (hν n) (Nat.cast_nonneg (W n*L n))
  filter_upwards [hs.eventually_ge_atTop (max 1 (8*R/δ))] with n hSn
  have hS : 0<s n := zero_lt_one.trans_le ((le_max_left _ _).trans hSn)
  have hR : R/s n≤δ/8 := by
    apply (div_le_iff₀ hS).mpr
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hSn)
    linarith
  have hSub : closedBall (z n) (R/s n)⊆bulk (δ/2) := by
    simpa only [zero_div,add_zero,norm_zero,zero_add] using
      unfolded_closedBall_subset_bulk hδ hδ' hS (hz n) (u:=0) (by simpa using hR)
  intro w hw
  apply hSub
  have hW : ‖(s n:ℂ)*(w-z n)‖≤R := by
    simpa only [Set.mem_preimage,mem_closedBall,dist_zero_right] using hw
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS] at hW
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ hS,mul_comm]
  exact hW

/-- All block-mass maximizers lie away from the cut collar and carry
a fixed positive part of the mass in their localization ball. -/
def cutMaximizerMassEvent {W L : ℕ} [NeZero L] (E : Finset (Fin L))
    (U : Set ℂ) (r : ℕ) (t : ℝ) : Set (BandMatrix W L) :=
  {A | ∀ z∈U,∀ v : BandVector W L,totalMass v=1 →
    (RightEigenpair A z v ∨ LeftEigenpair A z v) →
    ∀ x : Fin L,(∀ j,blockMass v j≤blockMass v x) →
      x∉cyclicEdgeCollar E r ∧ 1/4<(∑ b∈cyclicBlockBall x r,blockMass v b) ∧
      ∀ y : Site W L,y.1∈cyclicEdgeCollar E 1 → ‖v y‖≤t}

theorem cutMaximizerMassEvent_subset_entryEvent {W L : ℕ} [NeZero L] (E : Finset (Fin L))
    (U : Set ℂ) (r : ℕ) (t : ℝ) :
    cutMaximizerMassEvent (W:=W) E U r t⊆cutUnitEigenvectorEntryEvent E U t := by
  intro A hA z hz v hv hPair
  have : Nonempty (Fin L) := ⟨⟨0,NeZero.pos L⟩⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (blockMass v) Finset.univ_nonempty
  exact (hA z hz v hv hPair x (fun i ↦ hx i (Finset.mem_univ i))).2.2

def BulkPeriodicCutEigenvectorEntryLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → ∀ hL : (∀ n,4≤L n),
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (E : ∀ n,Finset (Fin (L n))) (M : ℕ),(∀ n,(E n).card≤M) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
            ∀ K : ℝ,0<K →
              let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
              let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
              Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
                (cutUnitEigenvectorEntryEvent (E n) (U n) (((W n*L n:ℕ):ℝ)^(-K)))ᶜ)
                atTop (𝓝 0)

def BulkPeriodicCutMaximizerMassLimit : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 →
    ∀ W L : ℕ→ℕ,(∀ n,1≤W n) → ∀ hL : (∀ n,4≤L n),
      Tendsto (fun n ↦ W n*L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
      ∀ (E : ∀ n,Finset (Fin (L n))) (M : ℕ),(∀ n,(E n).card≤M) →
        ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
          ∀ B : Set ℂ,MeasurableSet B → Bornology.IsBounded B →
            ∀ K : ℝ,0<K → ∃ a>0,
              let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
              let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
              let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
              Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real
                (cutMaximizerMassEvent (E n) (U n) (poissonCollarBlocks a (W n) (W n*L n))
                  (((W n*L n:ℕ):ℝ)^(-K)))ᶜ)
                atTop (𝓝 0)

set_option maxHeartbeats 1100000 in
theorem bulkPeriodicCutMaximizerMassLimit_of_mean_and_densityLower
    (hMean : BulkGrowingWindowMeanUpper matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicCutMaximizerMassLimit := by
  intro δ hδ hδ' W L hW hL hN hScale E M hM z hz B hB hBb K hK
  let : ∀ n,NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let hW₀ n : 0<W n := hW n
  let : ∀ n,NeZero (L n*W n) := fun n ↦ ⟨Nat.mul_ne_zero (NeZero.ne _) (hW₀ n).ne'⟩
  let μ n := matrixLaw (W n) (L n)
  let N n := W n*L n
  let s n := Real.sqrt ((N n:ℝ)*bulkMeanDensityLimit (W n) (z n))
  let U n := (fun w : ℂ ↦ (s n:ℂ)*(w-z n)) ⁻¹' B
  obtain ⟨R,hR,hBR⟩ := hBb.subset_ball_lt 0 (0:ℂ)
  obtain ⟨d,hd,hν⟩ := hLower δ hδ hδ'
  have hBulk := unfolded_preimage_subset_bulk_eventually hδ hδ'.le hd W L hN z hz
    (fun n ↦ hν (W n) (hW n) _ (hz n)) R
  obtain ⟨D,hD,c,hc,hEnvelope⟩ := exists_periodicBulkEigenvectorEnvelope_event
    (by positivity : 0<δ/2) (by linarith : δ/2<1)
  obtain ⟨a,ha,hSmall⟩ := eventually_periodicCutEnvelope_small W L hW hN hc hK
  refine ⟨a,ha,?_⟩
  let r n := poissonCollarBlocks a (W n) (N n)
  let G n := cyclicEdgeCollar (E n) (2*r n)
  have hFrac : Tendsto (fun n ↦ ((G n).card:ℝ)/(L n:ℝ)) atTop (𝓝 0) :=
    tendsto_cyclicEdgeCollarFraction ha W L hW hL hN hScale E M hM
  obtain ⟨C,hC,b,hb,hBound⟩ := bulkGrowingWindowPeriodicEigenlineBlockSetBound_of_mean hMean
    δ hδ hδ' W L hW hL hN hScale
  have hRad : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (N n) (R+1)) atTop (𝓝 0) := by
    have hRoot := hScale.sqrt.sqrt
    simp only [Real.sqrt_zero] at hRoot
    simpa only [poissonObservationErrorScale,mul_zero] using
      hRoot.const_mul ((1+(R+1))^2*Real.sqrt (1+(R+1)))
  have hInv : Tendsto (fun n ↦ (N n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hUpper : Tendsto (fun n ↦ D*(N n:ℝ)⁻¹+
      C*((G n).card/(L n:ℝ))*volume.real B/(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_div,add_zero] using
      (hInv.const_mul D).add (((hFrac.const_mul C).mul_const (volume.real B)).div_const (1/4:ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hUpper
  filter_upwards [hBulk,hSmall,hBound,(tendsto_order.mp hRad).2 b hb] with n hBulkN hSmallN hBoundN hbN
  obtain ⟨F,_,hPF,hEnv⟩ := hEnvelope (W n) (L n) (hW₀ n) (hL n)
  let V := {A : BandMatrix (W n) (L n) | periodicEigenlineWindowBlockSetFailure (U n) (G n) (1/4) A}
  have hInc : (cutMaximizerMassEvent (E n) (U n) (r n) ((N n:ℝ)^(-K)))ᶜ⊆Fᶜ∪V := by
    intro A hA
    by_contra h
    have hF : A∈F := not_not.mp (not_or.mp h).1
    have hV : ¬periodicEigenlineWindowBlockSetFailure (U n) (G n) (1/4) A := (not_or.mp h).2
    apply hA
    intro w hw v hv hvPair x hx
    have hwBulk : w∈bulk (δ/2) := hBulkN (hBR.trans ball_subset_closedBall hw)
    have hMass : (∑ x∈G n,blockMass v x)≤1/4 := by
      by_contra! hgt
      rcases hvPair with hR | hL
      · exact hV (Or.inl ⟨w,hw,v,hv,hR,hgt⟩)
      · exact hV (Or.inr ⟨w,hw,v,hv,hL,hgt⟩)
    let X : Site (W n) (L n) := (x,⟨0,hW₀ n⟩)
    have hVenv (y : Site (W n) (L n)) := hEnv A hF w hwBulk v v hv hv hvPair hvPair X y hx
    have hr : 1≤r n := poissonCollarBlocks_pos _ _ _
    have hEntry := small_entries_on_cuts_of_envelope (E n) hr (hW₀ n) hv (by positivity)
      hc.le hVenv hSmallN.2 hMass
    have hBall := blockBallMass_ge_of_uniform_tail (x:=x) (r:=r n) hv (fun y hy ↦
      (hVenv y).trans (cyclicSiteEnvelope_le_of_dist (hW₀ n) (by positivity) hc.le
        (outside_cyclicBlockBall_siteDistance_ge (x:=X) hy)))
    exact ⟨hEntry.1,by linarith only [hBall,hSmallN.2],fun y hy ↦ (hEntry.2 y hy).trans hSmallN.1⟩
  have h₁ : (μ n).real Fᶜ≤D*(N n:ℝ)⁻¹ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPF
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have h₂ : (μ n).real V≤C*((G n).card/(L n:ℝ))*volume.real B/(1/4:ℝ) :=
    hBoundN R hR hbN.le (z n) (hz n) B hB (hBR.trans ball_subset_closedBall) (G n) (1/4) (by norm_num)
  exact ((measureReal_mono hInc (measure_ne_top (μ n) _)).trans (measureReal_union_le Fᶜ V)).trans
    (add_le_add h₁ h₂)

theorem bulkPeriodicCutEigenvectorEntryLimit_of_maximizerMass
    (h : BulkPeriodicCutMaximizerMassLimit) : BulkPeriodicCutEigenvectorEntryLimit := by
  intro δ hδ hδ' W L hW hL hN hScale E M hM z hz B hB hBb K hK _ s U
  obtain ⟨a,_,ha⟩ := h δ hδ hδ' W L hW hL hN hScale E M hM z hz B hB hBb K hK
  refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ ?_) ha
  apply measureReal_mono (compl_subset_compl.mpr (cutMaximizerMassEvent_subset_entryEvent
    (W:=W n) (E n) (U n) (poissonCollarBlocks a (W n) (W n*L n)) (((W n*L n:ℕ):ℝ)^(-K))))

theorem bulkPeriodicCutEigenvectorEntryLimit_of_mean_and_densityLower
    (hMean : BulkGrowingWindowMeanUpper matrixLaw)
    (hLower : ∀ δ : ℝ,0<δ → δ<1 →
      ∃ c>0,∀ W : ℕ,1≤W → ∀ z∈bulk δ,c≤bulkMeanDensityLimit W z) :
    BulkPeriodicCutEigenvectorEntryLimit :=
  bulkPeriodicCutEigenvectorEntryLimit_of_maximizerMass
    (bulkPeriodicCutMaximizerMassLimit_of_mean_and_densityLower hMean hLower)

end NHBandPoisson
