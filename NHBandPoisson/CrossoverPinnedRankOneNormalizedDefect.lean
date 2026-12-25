module

public import NHBandPoisson.CrossoverPinnedRankOneDefect
public import NHBandPoisson.CrossoverRankOneDefectSetLimit
public import NHBandPoisson.GinibreFlatScalarCalibration

/-! The two pinned volumes, flat determinant and common gamma
factors normalize the rank-one defect-sector bound. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem crossoverRankOneFlatBorder_volume_le (l : ℕ) (a : ℂ) (ha : ‖a‖^2<1) :
    let F := ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖
    let Δ := ‖(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)‖
    0 < Δ ∧ ((l+1:ℕ):ℝ)^2*F ≤ Δ := by
  intro F Δ
  let r := 1-‖a‖^2
  let b := (3/2:ℝ)/r
  have hr : 0<r := sub_pos.mpr ha
  have hb : 1≤b := by
    apply (le_div_iff₀ hr).mpr
    unfold r
    nlinarith only [sq_nonneg ‖a‖]
  have hCal := ginibreFlatScalarJacobi_calibration l 1 a ha
  have hEq : Δ = ((l+1:ℕ):ℝ)^2*F*b := by
    have h := congrArg (fun x : ℂ ↦ ‖x‖) hCal
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_one,pow_one,norm_mul,norm_pow,
      Complex.norm_natCast,Complex.norm_real,Complex.norm_ofNat,norm_inv,b,div_eq_mul_inv,r,
      Real.norm_of_nonneg hr.le,Complex.norm_div,Δ,F] using h.symm
  have hF : 0<F := norm_pos_iff.mpr
    (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l:=l) (k:=1) a
      (δ := r) hr le_rfl).1.ne_zero
  rw [hEq]
  exact ⟨by positivity,le_mul_of_one_le_right (by positivity) hb⟩

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I₀" => (J × (Fin 1 × Fin 1))
local notation "S" => (I₀ ⊕ I₀)

def crossoverPinnedRankOneNormalizedDefectMass (s ε : ℝ) (D : Finset J) (n : ℕ) (a : ℂ)
    (P : (Fin l → ℝ × ℝ) → Matrix S (Fin 2) ℂ) (Q : (Fin l → ℝ × ℝ) → Matrix (Fin 2) S ℂ)
    (f : (Fin l → ℝ × ℝ) → ℝ) : ℝ :=
  let W := (n+1:ℝ)
  let q := ‖a‖^2
  let Δ := ‖(ginibreTangentFourierDeterminant l q:ℂ)‖
  let Z := ∫⁻ y : Fin l → ℝ, ginibreScalarTangentFreeWeight q W y
  let G := crossoverRadialGammaConstant n W q
  ((l+1:ℕ):ℝ)^2*(∫⁻ z, crossoverPinnedRankOneDefectDensity s ε D n a P Q f z).toReal/
    (Δ*G^(l+1)*Z.toReal^2)

set_option maxHeartbeats 2200000 in
theorem exists_crossoverPinnedRankOneNormalizedDefectMass_bounded {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ C K ρ c α C₁ : ℝ,
      0<ε₀ ∧ 0<C ∧ 1≤K ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ c≤1 ∧ 0<α ∧ 0<C₁ ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ ε ∈ Ioc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (s : ℝ),
      let I := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : (Fin l → ℝ × ℝ) → Matrix (I ⊕ I) (Fin 2) ℂ)
        (Q : (Fin l → ℝ × ℝ) → Matrix (Fin 2) (I ⊕ I) ℂ)
        (f : (Fin l → ℝ × ℝ) → ℝ),
      (∀ z, (P z)ᴴ*(P z)=1) → (∀ z, (Q z)*(Q z)ᴴ=1) →
      (∀ z, f z ≤ Real.exp (∑ i, |(crossoverPinnedScalarPair s z i).1|)) →
      let W := (n+1:ℝ)
      C ≤ α*W → 4*C ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W →
      crossoverPinnedRankOneNormalizedDefectMass s ε D n a P Q f ≤
        C*Real.exp (C*((l+1:ℕ):ℝ)*ρ^(n+1))*K^(D.card+1) *
          crossoverScalarDefectMajorant (l+1) (‖a‖^2) W ε δ c α C C₁ D.card ∧
      (∫⁻ z, crossoverPinnedRankOneDefectDensity s ε D n a P Q f z) ≠ ⊤ := by
  obtain ⟨ε₁,C,K,ρ,c,α,hε₁,hC,hK,hρ,hρ₁,hc,hc₁,hα,N,H⟩ :=
    exists_lintegral_crossoverPinnedRankOneDefectDensity_le hδ hδ₁
  obtain ⟨ε₂,C₁,hε₂,hC₁,H₁⟩ :=
    exists_crossoverScalarDefectLikelihood_finite_normalized_le hδ hδ₁ hc hc₁ hα
      (show (0:ℝ)<1 by norm_num) hC.le
  refine ⟨min ε₁ ε₂,C,K,ρ,c,α,C₁,lt_min hε₁ hε₂,hC,hK,hρ,hρ₁,hc,hc₁,hα,hC₁,N,?_⟩
  intro n hn l hl a ha ε hε D s I P Q f hP hQ hf W hCW hWidth hGap
  let q := ‖a‖^2
  let E := insert (Fin.last l) D
  let A := crossoverRegularScalarEdges E
  let e := finRotate (l+1)
  let F₀ := ginibreAdjacentSumOn A e (crossoverPositiveScalarRemainder q ∘ ginibreEuclideanClip ε)
  let F₁ := ginibreAdjacentSumOn A e (crossoverCompactScalarRemainder q ∘ ginibreEuclideanClip ε)
  let X := crossoverRetainedScalarLikelihood q c W C (-W) E F₀ *
    crossoverRetainedScalarLikelihood q c W C W E F₁ *
    crossoverDroppedDefectCoordinateMass D (Fin.last l) (α*W) C ε
  let F := ‖(ginibreRingGaugedAugmentedFlat l 1 a).det‖
  let Δ := ‖(ginibreTangentFourierDeterminant l q:ℂ)‖
  let Z := ∫⁻ y : Fin l → ℝ, ginibreScalarTangentFreeWeight q W y
  let G := crossoverRadialGammaConstant n W q
  let L : ℝ := ((l+1:ℕ):ℝ)
  let M := C*K^E.card*F*G^(l+1)*Real.exp (C*L*ρ^(n+1))
  let Y := ∫⁻ z, crossoverPinnedRankOneDefectDensity s ε D n a P Q f z
  have hW : 1 ≤ W := by unfold W; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hq₀ : 0 ≤ q := sq_nonneg _
  have hq : q ≤ 1-δ := by unfold q; linarith only [ha]
  have hq' : q < 1 := hq.trans_lt (sub_lt_self _ hδ)
  have he (i : Fin (l+1)) : e.symm i ≠ i := fun h ↦
    finRotate_ne_self hl i (by simpa only [e,Equiv.apply_symm_apply] using (congrArg e h).symm)
  have hA (i : Fin (l+1)) (hi : i ∈ A) : i ∉ E ∧ e.symm i ∉ E := (Finset.mem_filter.mp hi).2.symm
  have hM : 0 ≤ M := by
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    unfold M F G crossoverRadialGammaConstant
    positivity
  have hY : Y ≤ ENNReal.ofReal M*X :=
    H n hn hl a ha ε ⟨hε.1.le,hε.2.trans (min_le_left _ _)⟩ D s P Q f hP hQ hf hCW
  obtain ⟨hXtop,hX⟩ := H₁ e he hq₀ hq hW hCW hWidth hGap hε.1
    (hε.2.trans (min_le_right _ _)) D (Fin.last l) A hA (-W) W
    (by rw [abs_neg,abs_of_nonneg hW₀.le,one_mul]) (by rw [abs_of_nonneg hW₀.le,one_mul])
  change X ≠ ⊤ at hXtop
  change X.toReal/Z.toReal^2 ≤ _ at hX
  have hYreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXtop) hY
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at hYreal
  obtain ⟨hΔ,hF⟩ := crossoverRankOneFlatBorder_volume_le l a hq'
  obtain ⟨hZ₀,hZtop⟩ := lintegral_crossoverPinnedGaussian_ne_zero_top hq₀ hδ hδ₁ hq hW₀ l
  have hZ : 0<Z.toReal := ENNReal.toReal_pos hZ₀ hZtop
  have hG : 0<G := by unfold G crossoverRadialGammaConstant; positivity
  have hF' : L^2*F ≤ Δ := hF
  refine ⟨?_,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXtop) hY⟩
  change L^2*Y.toReal/(Δ*G^(l+1)*Z.toReal^2) ≤ _
  have hD : 0<Δ*G^(l+1)*Z.toReal^2 := by positivity
  apply (div_le_iff₀ hD).mpr
  apply (div_le_iff₀ (sq_pos_of_pos hZ)).mp at hX
  have hK' : K^E.card ≤ K^(D.card+1) := pow_le_pow_right₀ hK (Finset.card_insert_le _ _)
  have hY' := mul_le_mul_of_nonneg_left hYreal (sq_nonneg L)
  refine hY'.trans ?_
  calc
    _ = C*Real.exp (C*L*ρ^(n+1))*K^E.card*(L^2*F)*G^(l+1)*X.toReal := by unfold M; ring
    _ ≤ _ := (by
      gcongr :
      C*Real.exp (C*L*ρ^(n+1))*K^E.card*(L^2*F)*G^(l+1)*X.toReal ≤
        C*Real.exp (C*L*ρ^(n+1))*K^(D.card+1)*Δ*G^(l+1)*
          (crossoverScalarDefectMajorant (l+1) q W ε δ c α C C₁ D.card * Z.toReal^2)).trans_eq (by ring)

set_option maxHeartbeats 2200000 in
theorem exists_crossoverPinnedRankOneNormalizedDefectMass_le {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε₀ C K ρ c α C₁ : ℝ,
      0<ε₀ ∧ 0<C ∧ 1≤K ∧ 0<ρ ∧ ρ<1 ∧ 0<c ∧ c≤1 ∧ 0<α ∧ 0<C₁ ∧ ∃ N : ℕ,
      ∀ n≥N, ∀ {l : ℕ}, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ ε ∈ Ioc 0 ε₀, ∀ (D : Finset (Fin (l+1))) (s : ℝ),
      let I := Fin (l+1) × (Fin 1 × Fin 1)
      ∀ (P : (Fin l → ℝ × ℝ) → Matrix (I ⊕ I) (Fin 2) ℂ)
        (Q : (Fin l → ℝ × ℝ) → Matrix (Fin 2) (I ⊕ I) ℂ)
        (f : (Fin l → ℝ × ℝ) → ℝ),
      (∀ z, (P z)ᴴ*(P z)=1) → (∀ z, (Q z)*(Q z)ᴴ=1) →
      (∀ z, f z ≤ Real.exp (∑ i, |(crossoverPinnedScalarPair s z i).1|)) →
      let W := (n+1:ℝ)
      C ≤ α*W → 4*C ≤ Real.sqrt W → 2 ≤ min (δ/9) c * Real.sqrt W →
      crossoverPinnedRankOneNormalizedDefectMass s ε D n a P Q f ≤
        C*Real.exp (C*((l+1:ℕ):ℝ)*ρ^(n+1))*K^(D.card+1) *
          crossoverScalarDefectMajorant (l+1) (‖a‖^2) W ε δ c α C C₁ D.card := by
  obtain ⟨ε₀,C,K,ρ,c,α,C₁,hε,hC,hK,hρ,hρ₁,hc,hc₁,hα,hC₁,N,H⟩ :=
    exists_crossoverPinnedRankOneNormalizedDefectMass_bounded hδ hδ₁
  refine ⟨ε₀,C,K,ρ,c,α,C₁,hε,hC,hK,hρ,hρ₁,hc,hc₁,hα,hC₁,N,?_⟩
  intro n hn l hL a ha ε hε' D s I P Q f hP hQ hf W hCW hWidth hGap
  exact (H n hn hL a ha ε hε' D s P Q f hP hQ hf hCW hWidth hGap).1

end NHBandPoisson
