module

public import NHBandPoisson.GrowingDensityPinnedAnalyticScore
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform freezing of the analytic part of the marginal log score. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

def growingDensityPinAnalyticTerm (q a b : ℝ) (left right : Bool) : ℝ :=
  let D := 1+Real.exp (-a)+Real.exp b
  growingDensityPinVertexSlope a b left right/D*((D-6*q)/(D-3*q))

def growingDensityPinnedFrozenAnalyticScore (q : ℝ) (j : ℤ) : ℝ :=
  growingDensityPinnedMassSlope j+
    growingDensityPinAnalyticTerm q 0 0 (decide (j=(-1))) (decide (j=0))

theorem growingDensityPinnedAnalyticTerm_at_zero (q : ℝ) (left right : Bool) :
    growingDensityPinAnalyticTerm q 0 0 left right =
      ((if right then 1 else (0:ℝ))-(if left then 1 else 0))/3*((1-2*q)/(1-q)) := by
  unfold growingDensityPinAnalyticTerm growingDensityPinVertexSlope
  by_cases hq : q=1
  · subst q
    norm_num
  · have h₁ : (1:ℝ)-q≠0 := sub_ne_zero.mpr (Ne.symm hq)
    have h₂ : (3:ℝ)-3*q≠0 := by intro h; apply hq; linarith
    simp only [neg_zero, Real.exp_zero]
    have he : (1:ℝ)+1+1=3 := by norm_num
    rw [he]
    field_simp [h₁,h₂]
    ring

private theorem exists_growingDensityPinAnalyticTerm_sub_zero_le {δ : ℝ} (hδ : 0<δ) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ Icc 0 (1-δ), ∀ (a b η : ℝ), 0≤η → η≤δ/8 →
      |a|≤η → |b|≤η → ∀ left right : Bool,
      |growingDensityPinAnalyticTerm q a b left right-growingDensityPinAnalyticTerm q 0 0 left right|≤C*η := by
  let I := Icc (-(δ/8)) (δ/8)
  let S : Set (ℝ×ℝ×ℝ) := Icc 0 (1-δ) ×ˢ (I ×ˢ I)
  let D (v : ℝ×ℝ×ℝ) := 1+Real.exp (-v.2.1)+Real.exp v.2.2
  have hD : ContDiff ℝ 1 D := by
    unfold D
    exact ((contDiff_const.add (Real.contDiff_exp.comp (contDiff_fst.comp contDiff_snd).neg)).add
      (Real.contDiff_exp.comp (contDiff_snd.comp contDiff_snd)))
  have hD₀ (v : ℝ×ℝ×ℝ) : 0 < D v := by unfold D; positivity
  have hDq (v : ℝ×ℝ×ℝ) (hv : v∈S) : 0 < D v-3*v.1 := by
    have hq : v.1 ≤ 1-δ := hv.1.2
    have ha : v.2.1 ≤ δ/8 := hv.2.1.2
    have hb : -(δ/8) ≤ v.2.2 := hv.2.2.1
    unfold D
    linarith only [hδ,hq,ha,hb,Real.add_one_le_exp (-v.2.1),Real.add_one_le_exp v.2.2]
  have hConv : Convex ℝ S := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hComp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hSmooth (left right : Bool) :
      ContDiffOn ℝ 1 (fun v : ℝ×ℝ×ℝ ↦
        growingDensityPinAnalyticTerm v.1 v.2.1 v.2.2 left right) S := by
    let L (v : ℝ×ℝ×ℝ) := growingDensityPinVertexSlope v.2.1 v.2.2 left right
    have hL : ContDiff ℝ 1 L := by
      unfold L growingDensityPinVertexSlope
      cases left <;> cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        fun_prop
    have hQ (c : ℝ) : ContDiff ℝ 1 (fun v : ℝ×ℝ×ℝ ↦ D v-c*v.1) :=
      hD.sub ((contDiff_const (c:=c)).mul contDiff_fst)
    exact (hL.contDiffOn.div hD.contDiffOn (fun v _ ↦ (hD₀ v).ne')).mul
      ((hQ 6).contDiffOn.div (hQ 3).contDiffOn (fun v hv ↦ (hDq v hv).ne'))
  choose K hK using fun l r ↦ (hSmooth l r).exists_lipschitzOnWith
    (by norm_num) hConv hComp
  let C := max (max (K false false) (K false true)) (max (K true false) (K true true))
  refine ⟨(C:ℝ),NNReal.coe_nonneg _,?_⟩
  intro q hq a b η hη hη' ha hb l r
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hx : (q,a,b) ∈ S := ⟨hq,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  have h0 : (q,0,0) ∈ S := ⟨hq, by
    unfold I
    refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  have hC : K l r ≤ C := by
    cases l <;> cases r
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hDist := (hK l r).dist_le_mul _ hx _ h0
  simp only [Real.dist_eq, Prod.dist_eq, sub_self, abs_zero, sub_zero] at hDist
  refine hDist.trans (mul_le_mul (show (K l r:ℝ)≤(C:ℝ) by exact_mod_cast hC) ?_
    (by positivity) (NNReal.coe_nonneg _))
  exact max_le hη (max_le ha hb)

theorem exists_growingDensityPinnedMarginalScore_sub_frozen_le {δ M : ℝ}
    (hδ : 0<δ) (hM : 0≤M) :
    ∃ C > 0, ∀ (k : ℕ) {n : ℕ} (r : Fin (n+2)) (q : ℝ), q∈Icc 0 (1-δ) →
      12≤δ*((k:ℝ)+2) → ∀ (l s : Fin (n+1)), l.succ=r → s.castSucc=r →
      ∀ (i : Fin (n+1)) (y : Fin (n+1)→ℝ) (η : ℝ), 0≤η → η≤δ/8 →
      |y l|≤η → |y s|≤η → |growingDensityPinnedBranchRatio k r q y|≤M →
      |growingDensityPinnedMarginalScore k r q i y-
        (growingDensityPinnedFrozenAnalyticScore q (growingDensityPathOffset r.val i)+
          growingDensityPinnedBranchLogScore (k+2) r true q y i)| ≤ C*η+C/((k:ℝ)+2) := by
  obtain ⟨C₁,hC₁,hMain⟩ := exists_growingDensityPinnedMarginalScore_sub_transverse_le
    hδ (show 0<δ/2 by positivity) hM
  obtain ⟨C₂,hC₂,hFlat⟩ := exists_growingDensityPinAnalyticTerm_sub_zero_le hδ
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro k n r q hq hW l s hl hs i y η hη hη' ha hb hRatio
  let j := growingDensityPathOffset r.val i
  let D := openPathVertexRatio y r
  let t := growingDensityIncrementTilt r q y
  let u := growingDensityPinVertexSlope (y l) (y s) (decide (l=i)) (decide (s=i))
  have hD : D=1+Real.exp (-y l)+Real.exp (y s) := openPathVertexRatio_eq_two_incident r l s hl hs y
  have hD₀ : 0<D := openPathVertexRatio_pos _ _
  have hD' : 3-2*η ≤ D := by
    rw [hD]
    linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1,Real.add_one_le_exp (-y l),Real.add_one_le_exp (y s)]
  have ht₀ : 0≤t := (growingDensityIncrementTilt_mem_Icc r hq.1 y).1
  have htEq : t=3*q/D := rfl
  have hqU : q≤1-δ := hq.2
  have hδ₁ : δ≤1 := by linarith [hq.1]
  have htU : t≤1-δ/2 := by
    rw [htEq]
    apply (div_le_iff₀ hD₀).mpr
    have h := mul_le_mul_of_nonneg_left hD' (show 0≤1-δ/2 by linarith)
    nlinarith only [h,hqU,hη,hη',hδ,hδ₁,mul_nonneg hδ.le hη]
  have hT : 0<1-t := by linarith
  have hDen : D-3*q≠0 := by
    rw [show D-3*q=D*(1-t) by rw [htEq]; field_simp [hD₀.ne']]
    exact (mul_pos hD₀ hT).ne'
  have hI : l=i ↔ j=(-1) := by
    have h := congrArg Fin.val hl
    change l.val+1=r.val at h
    unfold j growingDensityPathOffset
    constructor
    · rintro rfl
      omega
    · intro H
      apply Fin.ext
      omega
  have hJ : s=i ↔ j=0 := by
    have h := congrArg Fin.val hs
    change s.val=r.val at h
    unfold j growingDensityPathOffset
    constructor
    · rintro rfl
      omega
    · intro H
      apply Fin.ext
      omega
  have hE : growingDensityPinnedBranchPrefactorScore k r true q i y+
      growingDensityPinnedTiltScore r q i y/(1-t) =
      growingDensityPinnedMassSlope j+
        growingDensityPinAnalyticTerm q (y l) (y s) (decide (l=i)) (decide (s=i))+
          growingDensityPinnedBranchLogScore (k+2) r true q y i := by
    rw [growingDensityPinnedBranchPrefactorScore_eq k r true hδ hq hW l s hl hs i y,
      growingDensityPinnedTiltScore_eq r q l s hl hs i y]
    change growingDensityPinnedMassSlope j+u/D+_+ (-(3*q)*u/D^2)/(1-t)=_
    have hAux : u/D+(-(3*q)*u/D^2)/(1-t) =
        growingDensityPinAnalyticTerm q (y l) (y s) (decide (l=i)) (decide (s=i)) := by
      unfold growingDensityPinAnalyticTerm
      rw [← hD]
      change u/D+(-(3*q)*u/D^2)/(1-t)=u/D*((D-6*q)/(D-3*q))
      rw [htEq]
      have he : 1-3*q/D=(D-3*q)/D := by field_simp
      rw [he]
      field_simp [hD₀.ne',hDen]
      ring
    linarith only [hAux]
  have ha' := hMain k r q hq hW (by linarith) i y hRatio ⟨ht₀,htU⟩
  rw [hE] at ha'
  let K := growingDensityPinnedBranchLogScore (k+2) r true q y i
  let H := growingDensityPinnedMassSlope j
  let A := growingDensityPinAnalyticTerm q (y l) (y s) (decide (l=i)) (decide (s=i))
  let B := growingDensityPinAnalyticTerm q 0 0 (decide (l=i)) (decide (s=i))
  have hF : growingDensityPinnedFrozenAnalyticScore q j=H+B := by
    unfold growingDensityPinnedFrozenAnalyticScore H B
    simp only [hI,hJ]
  have hB : |A-B|≤C₂*η := hFlat q hq (y l) (y s) η hη hη' ha hb _ _
  change |growingDensityPinnedMarginalScore k r q i y-(growingDensityPinnedFrozenAnalyticScore q j+K)|≤_
  rw [hF, show growingDensityPinnedMarginalScore k r q i y-(H+B+K)=
    (growingDensityPinnedMarginalScore k r q i y-(H+A+K))+(A-B) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ha' hB).trans ?_)
  have hηC := mul_le_mul_of_nonneg_right (show C₂ ≤ C₁+C₂ by linarith) hη
  have hWC := div_le_div_of_nonneg_right (show C₁ ≤ C₁+C₂ by linarith) (by positivity : 0≤(k:ℝ)+2)
  linarith only [hηC,hWC]

end NHBandPoisson
