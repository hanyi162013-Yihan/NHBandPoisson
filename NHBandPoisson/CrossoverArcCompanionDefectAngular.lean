module

public import NHBandPoisson.CrossoverArcCompanionRegularEdgeWeight

/-! Absolute bound on the original signed radial integral at a spatial source.
All regular angular factors retain the centered action, while damaged edges
retain their Gaussian angular penalty. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverArcCompanionNormalizedRadialIntegral (k : ℕ) (b y : J → ℝ) (a g : J → ℂ) (w : ℂ) : ℂ :=
  ((crossoverRankOnePhysicalReciprocalJacobian b:ℂ)/(ginibreFlatAugmentedSiteEdge (l+1) 0).det)*
    ∫ x, crossoverArcCenteredCompanionRadialIntegrand k b y a g w x
      ∂Measure.pi (fun _ : J ↦ expMeasure (k+1:ℝ))

theorem exists_norm_crossoverArcCompanionNormalizedRadialIntegral_le :
    ∃ ε δ r A C H K c : ℝ, 0 < ε ∧ 0 < δ ∧ 0 < r ∧ r < 1 ∧ 0 < A ∧ 0 < C ∧
      1 ≤ H ∧ 0 < K ∧ 0 < c ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ l : ℕ, 3 ≤ l+1 →
      ∀ (D : Finset (Fin (l+1))) (x : Fin l → ℝ) (y : Fin (l+1) → ℝ)
        (a g : Fin (l+1) → ℂ) (w : ℂ) (B Q : ℝ),
      let b := Fin.snoc (α:=fun _ ↦ ℝ) x (-∑ i, x i)
      let L := ((l+1:ℕ):ℝ)
      let W := (k+1:ℝ)
      let q (i : Fin (l+1)) := ‖a i+w*g i‖^2
      (∀ i ∉ D, |b i| ≤ ε ∧ |y i| ≤ ε) → (∀ i, |y i| ≤ Real.pi) →
      (∀ i, ‖g i‖ ≤ 1) → (∀ i, ‖a i‖ ≤ B) → (∀ i, q i ≤ Q) → Q ≤ δ →
      ‖crossoverArcCompanionNormalizedRadialIntegral k b y a g w‖ ≤
        A*(H*L)^(6*D.card)*(crossoverRadialGammaConstant k W 0)^(l+1)*
          Real.exp (C*crossoverArcDefectCutEnergy D b y (Q+r^(k+1)) + 4*(∑ i, |b i|) +
            K*L*(‖w‖+4*B) + 2*W*(∑ i,q i) - W*(∑ i,crossoverRankOneMixedAngularEnergy 0 c D y i)) := by
  obtain ⟨ε₀,δ₀,A,C₀,K,H₀,r₀,c,C₁,hε₀,hδ₀,hA,hC₀,hK,hH₀,hr₀,hr₀',hc,hC₁,N₀,hDef⟩ :=
    exists_crossoverArcCompanionMixedDefectIntegral_le
  obtain ⟨ε₁,r₁,C₂,hε₁,hr₁,hr₁',hC₂,N₁,hSplit⟩ :=
    exists_crossoverRankOneSplitAngularProduct_le (q₀:=0) le_rfl zero_lt_one
  obtain ⟨η,_,_,hη,_,_,_,N₂,hMean⟩ := exists_crossoverArcCompanionRadialMean_regular
  let ε := min (min ε₀ ε₁) (min (η/2) (1/2))
  let δ := min δ₀ (1/2)
  let r := max r₀ r₁
  let H := max 1 H₀ * max 1 C₁
  let C := 2*C₀+C₂+4
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  refine ⟨ε,δ,r,A,C,H,K,c,lt_min (lt_min hε₀ hε₁) (lt_min (half_pos hη) (by norm_num)),
    lt_min hδ₀ (by norm_num),hr₀.trans_le (le_max_left _ _),max_lt hr₀' hr₁',hA,
    by unfold C; positivity,hH,hK,hc,max (max N₀ N₁) N₂,?_⟩
  intro k hk l hl D x y a g w B Q b L W q hs hy hg ha hq hQ
  let U := crossoverRegularScalarEdges D
  let E := crossoverRankOneRadialDefectSites D
  let T (i : Fin (l+1)) := crossoverRankOneAngularFactor (y ((finRotate (l+1)).symm i)) (y i)
  let s (i : Fin (l+1)) := (y ((finRotate (l+1)).symm i))^2+(y i)^2
  let M := crossoverArcCompanionRadialMoment k 0 a g w y
  let M₀ (i : Fin (l+1)) := crossoverRankOneRadialMoment k 0 W 0 (T i)
  let G := crossoverRadialGammaConstant k W 0
  let F := 4*(∑ i, |b i|)+K*L*(‖w‖+4*B)
  let d := ∑ i∈D, |b i|
  let Y := ∑ i, (crossoverCutScalarIncrements D y i)^2
  let V := W*∑ i,crossoverRankOneMixedAngularEnergy 0 c D y i
  let Z := C₀*crossoverArcDefectCutEnergy D b y (2*Q+2*r₀^(k+1))+4*d+F
  let R (i : Fin (l+1)) := C₁*G*Real.exp (-c*W*s i)
  have hW : 0 < W := by unfold W; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hG : 0 ≤ G := by unfold G crossoverRadialGammaConstant W; positivity
  have hQ₀ : 0 ≤ Q := (sq_nonneg _).trans (hq 0)
  have he₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have he₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη' : ε ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnz (i : Fin (l+1)) (hi : i ∈ U) : M i ≠ 0 := by
    have hmem := (Finset.mem_filter.mp hi).2
    exact (hMean k (by omega) l a g w y i ((hq i).trans (hQ.trans (min_le_right _ _)))
      (by linarith only [(hs _ hmem.1).2,(hs _ hmem.2).2,hη'])).1
  have hActual := ofReal_norm_integral_crossoverArcCenteredCompanionRadialIntegrand_le D k b y a g w hnz
  have hRad := hDef k (by omega) l hl D x y a g w B Q (fun i hi ↦
    ⟨(hs i hi).1.trans he₀,(hs i hi).2.trans he₀⟩) hy hg ha hq (hQ.trans (min_le_left _ _))
  have hReg := norm_prod_crossoverArcCompanionRadialMoment_regular_le k D a g w y
    (fun i hi ↦ (hs i hi).2.trans hh)
  have hPartition : (∑ i∈U,q i)+(∑ i∈E,q i) = ∑ i,q i := by
    rw [show E=Uᶜ from crossoverRankOneRadialDefectSites_eq_compl D,Finset.sum_add_sum_compl]
  have hqE : 0 ≤ ∑ i∈E,q i := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hExp : 2*W*(∑ i∈U,q i)+W*(∑ i∈E,q i) ≤ 2*W*(∑ i,q i) := by
    rw [← hPartition]
    nlinarith only [mul_nonneg hW.le hqE]
  have hordinary : ‖∏ i∈U,M₀ i‖*(∏ i∈E,R i) ≤ C₁^E.card*G^(l+1)*Real.exp (C₂*(L*r₁^(k+1)+Y)-V) :=
    hSplit k (by omega) l (q:=0) le_rfl le_rfl D y (fun i hi ↦ (hs i hi).2.trans he₁) c C₁ hC₁.le
  have hcost : (H₀*L)^(6*D.card)*C₁^E.card ≤ (H*L)^(6*D.card) := by
    have hcard : E.card ≤ 6*D.card := (card_crossoverRankOneRadialDefectSites_le D).trans (by omega)
    have h₁ := pow_le_pow_left₀ (mul_nonneg hH₀.le hL)
      (mul_le_mul_of_nonneg_right (le_max_right 1 H₀) hL) (6*D.card)
    have h₂ := (pow_le_pow_left₀ hC₁.le (le_max_right 1 C₁) E.card).trans
      (pow_le_pow_right₀ (le_max_left 1 C₁) hcard)
    exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by unfold H; rw [← mul_pow]; congr 1; ring)
  have hprod : (∏ i∈E,R i) = (C₁*G)^E.card*Real.exp (-c*W*(∑ i∈E,s i)) := by
    unfold R
    rw [Finset.prod_mul_distrib,Finset.prod_const,← Real.exp_sum,← Finset.mul_sum]
  have hRad' : crossoverArcCompanionMixedDefectIntegral D k b y a g w ≤
      ENNReal.ofReal (A*(H₀*L)^(6*D.card)*Real.exp Z*(∏ i∈E,R i)*Real.exp (W*(∑ i∈E,q i))) := by
    refine hRad.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), hprod]
    congr 1
    have hG' : G=(k.factorial:ℝ)/W^k := by simp [G,crossoverRadialGammaConstant]
    change A*(H₀*L)^(6*D.card)*Real.exp _*((C₁*((k.factorial:ℝ)/W^k))^E.card*
      Real.exp (W*(∑ i∈E,q i)-c*W*(∑ i∈E,s i))) = _
    rw [show W*(∑ i∈E,q i)-c*W*(∑ i∈E,s i) =
      W*(∑ i∈E,q i)+(-c*W*(∑ i∈E,s i)) by ring, Real.exp_add (W*_) _,hG']
    unfold Z F d b L
    ring_nf
  let J₀ := crossoverArcDefectCutEnergy D b y (Q+r^(k+1))
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb₂ : 0 ≤ ∑ i,(crossoverCutScalarIncrements D b i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr : 0 ≤ r := hr₀.le.trans (le_max_left _ _)
  have hJ₀ : d ≤ J₀ := by
    change d ≤ d + _ + Y + L*(Q+r^(k+1))
    linarith only [hY,hb₂,mul_nonneg hL (add_nonneg hQ₀ (pow_nonneg hr (k+1)))]
  have hp₀ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le (le_max_left r₀ r₁) (k+1)) hL
  have hp₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le (le_max_right r₀ r₁) (k+1)) hL
  have hcost₀ : crossoverArcDefectCutEnergy D b y (2*Q+2*r₀^(k+1)) ≤ 2*J₀ := by
    unfold J₀ crossoverArcDefectCutEnergy
    change d+_+Y+L*(2*Q+2*r₀^(k+1)) ≤ 2*(d+_+Y+L*(Q+r^(k+1)))
    linarith only [hp₀,hd,hY,hb₂]
  have hcost₁ : L*r₁^(k+1)+Y ≤ J₀ := by
    unfold J₀ crossoverArcDefectCutEnergy
    change _ ≤ d+_+Y+L*(Q+r^(k+1))
    linarith only [hp₁,hd,hb₂,mul_nonneg hL hQ₀]
  have hZ : Z + (C₂*(L*r₁^(k+1)+Y)-V) + 2*W*(∑ i∈U,q i)+W*(∑ i∈E,q i) ≤
      C*J₀+F+2*W*(∑ i,q i)-V := by
    unfold Z C
    linarith only [mul_le_mul_of_nonneg_left hcost₀ hC₀.le,
      mul_le_mul_of_nonneg_left hcost₁ hC₂.le,hJ₀,hExp]
  have hx := hActual.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hReg) hRad')
  change ENNReal.ofReal ‖crossoverArcCompanionNormalizedRadialIntegral k b y a g w‖ ≤
    ENNReal.ofReal (‖∏ i∈U,M₀ i‖*Real.exp (2*W*(∑ i∈U,q i))) *
    ENNReal.ofReal (A*(H₀*L)^(6*D.card)*Real.exp Z*(∏ i∈E,R i)*Real.exp (W*(∑ i∈E,q i))) at hx
  rw [← ENNReal.ofReal_mul (by positivity)] at hx
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx).trans ?_
  calc
    _ = A*(H₀*L)^(6*D.card)*Real.exp Z*(‖∏ i∈U,M₀ i‖*(∏ i∈E,R i))*
        Real.exp (2*W*(∑ i∈U,q i))*Real.exp (W*(∑ i∈E,q i)) := by ring
    _ ≤ A*(H₀*L)^(6*D.card)*Real.exp Z*(C₁^E.card*G^(l+1)*Real.exp (C₂*(L*r₁^(k+1)+Y)-V))*
        Real.exp (2*W*(∑ i∈U,q i))*Real.exp (W*(∑ i∈E,q i)) := by gcongr
    _ = A*((H₀*L)^(6*D.card)*C₁^E.card)*G^(l+1)*
        Real.exp (Z + (C₂*(L*r₁^(k+1)+Y)-V) + 2*W*(∑ i∈U,q i)+W*(∑ i∈E,q i)) := by
      rw [Real.exp_add _ (W*_ ),Real.exp_add _ (2*W*_),Real.exp_add Z]; ring
    _ ≤ A*(H*L)^(6*D.card)*G^(l+1)*Real.exp (C*J₀+F+2*W*(∑ i,q i)-V) := by gcongr
    _ = _ := by
      unfold F
      congr 2
      ring

end NHBandPoisson
