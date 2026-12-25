module

public import NHBandPoisson.CrossoverArcCenterDeterminantEnergy
public import NHBandPoisson.CrossoverArcPhysicalBackgroundLaw

/-! All positive integer moments of the exact physical background on the
regular chart admit explicit quadratic and quartic winding costs. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace NHBandPoisson

local notation "Ω[" l "]" => (Fin (l+1)→ℝ) × (Fin (l+1)→ℝ)

def crossoverArcCutPhysicalBackground {l : ℕ} (ρ : ℝ) (k : ℕ) (m : ℤ) : Ω[l]→ℂ :=
  (crossoverRankOneRegularChartReference ρ k 0 m).indicator (fun x ↦ (crossoverArcPhysicalBackgroundPathPair k m x).1)

theorem measurable_crossoverArcCutPhysicalBackground {l : ℕ} (hl : 3≤l+1) (ρ : ℝ) (k : ℕ) (m : ℤ) :
    Measurable (crossoverArcCutPhysicalBackground (l:=l) ρ k m) :=
  (measurable_crossoverArcPhysicalBackgroundPathPair hl k m).fst.indicator
    (measurableSet_crossoverRankOneRegularChartReference _ _ _ _)

theorem exists_integral_norm_pow_crossoverArcCutPhysicalBackground_le {p : ℕ} (hp : 0<p) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∃ N : ℕ, ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ m : ℤ, ∀ ρ∈Ioc 0 r,
      let W := ((k+1:ℕ):ℝ)
      let L := ((l+1:ℕ):ℝ)
      let d := crossoverRankOneWindingMean (l+1) m
      let ν := crossoverGaussianBlockLaw (l+1)
      let U (x : Ω[l]) := ‖crossoverArcCutPhysicalBackground ρ k m x‖^p
      Integrable U (ν.prod ν) ∧ (∫ x,U x ∂ν.prod ν)≤2*Real.exp (C*(L/W+W*L*d^4+L*d^2)) := by
  obtain ⟨rD,B,hrD,hB,HD⟩ := exists_norm_crossoverArcCenteredDeterminant_le_exp_energy
  obtain ⟨rS,C,hrS,hC,N,HS⟩ := exists_integral_cut_crossoverRankOneScalarLikelihood_pow_le (δ:=1) zero_lt_one le_rfl (2*p)
  let s := 2*(p:ℝ)*B
  have hs : 0≤s := by unfold s; positivity
  obtain ⟨K,hK,N₁,HE⟩ := exists_integrable_and_integral_exp_crossoverRankOneMixedReferenceEnergy_le (δ:=1) zero_lt_one le_rfl s hs
  refine ⟨min 1 (min rD rS),max C K,lt_min zero_lt_one (lt_min hrD hrS),hC.trans_le (le_max_left _ _),max N N₁,?_⟩
  intro k hk l hl m ρ hρ W L d ν U
  let b := crossoverRankOneScalarReference (l:=l) 0 W
  let y (x : Ω[l]) (i : Fin (l+1)) := b x.2 i+d
  let E (x : Ω[l]) := ∑ i, ((b x.1 i)^2+(y x i)^2)
  let G (x : Ω[l]) := Real.exp (s*E x)
  let S := crossoverRankOneRegularChartReference (l:=l) ρ k 0 m
  let F := S.indicator (fun x ↦ ‖Complex.exp (crossoverRankOneScalarLogReference k 0 m x)‖^(2*p))
  have hbulk : (1:ℝ)≤1-‖(0:ℂ)‖^2 := by norm_num
  obtain ⟨hF,hF'⟩ := HS k ((le_max_left _ _).trans hk) l hl 0 hbulk m hρ.1
    ((hρ.2.trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨hG,hG'⟩ := HE k ((le_max_right _ _).trans hk) l (q:=0) (q':=0) le_rfl (by norm_num) le_rfl (by norm_num) d
  have hDom (x : Ω[l]) : U x≤F x+G x := by
    by_cases hx : x∈S
    · have hStep i : |b x.1 i|+|y x i|≤ρ := by
        simpa only [b,y,d,W,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using hx i
      have hT i : crossoverRankOneAngularFactor (y x ((finRotate (l+1)).symm i)) (y x i)≠0 := by
        intro hz
        have h := norm_crossoverRankOneAngularFactor_sub_one_le (y x ((finRotate (l+1)).symm i)) (y x i)
        rw [hz,zero_sub,norm_neg,norm_one] at h
        linarith only [h,hStep i,hStep ((finRotate (l+1)).symm i),abs_nonneg (b x.1 i),
          abs_nonneg (b x.1 ((finRotate (l+1)).symm i)),hρ.2.trans (min_le_left _ _)]
      let V := crossoverRankOneFiniteRegularDeterminantRatioReference k 0 m x
      have hV : ‖V‖≤Real.exp (B*E x) := by
        have he := HD l hl (b x.1) (y x) m (sum_crossoverRankOneScalarReference _ _ _)
          (sum_crossoverRankOneReferenceIncrement_winding _ _ _ _) (fun i ↦
            (hStep i).trans ((hρ.2.trans (min_le_right _ _)).trans (min_le_left _ _)))
        unfold V crossoverRankOneFiniteRegularDeterminantRatioReference
        simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
        change ‖(crossoverRankOneRegularSiteEdge (b x.1) (y x) (crossoverRankOneFiniteRegularMean k 0 (y x)) 0).det/_‖≤_
        rw [crossoverRankOneFiniteRegularMean_center k (y x) hT]
        exact he
      have hV₂ : (‖V‖^p)^2≤G x := by
        rw [← pow_mul]
        refine (pow_le_pow_left₀ (norm_nonneg _) hV _).trans_eq ?_
        rw [← Real.exp_nat_mul]
        unfold G s
        congr 1
        push_cast
        ring
      have hLik := crossoverArcCenteredCompanionReferenceLikelihood_on_regular k m x (hρ.2.trans (min_le_left _ _)) hx
      let Z := ‖Complex.exp (crossoverRankOneScalarLogReference k 0 m x)‖^p
      have hZ : ‖Complex.exp (crossoverRankOneScalarLogReference k 0 m x)‖^(2*p)=Z^2 := by rw [mul_comm 2 p,pow_mul]
      change ‖S.indicator _ x‖^p≤S.indicator _ x+G x
      rw [indicator_of_mem hx,indicator_of_mem hx]
      change ‖crossoverArcCenteredCompanionReferenceLikelihood k m (crossoverRankOneFreeReferenceCoordinates 0 (k+1) x)‖^p≤_
      rw [hLik,norm_mul,mul_pow,hZ]
      change Z*‖V‖^p≤Z^2+G x
      nlinarith only [sq_nonneg (Z-‖V‖^p),sq_nonneg Z,sq_nonneg (‖V‖^p),hV₂]
    · change ‖S.indicator _ x‖^p≤S.indicator _ x+G x
      rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero,zero_pow hp.ne',zero_add]
      exact (Real.exp_pos _).le
  have hI : Integrable (fun x ↦ F x+G x) (ν.prod ν) := hF.add hG
  have hU : Integrable U (ν.prod ν) := hI.mono'
    ((measurable_crossoverArcCutPhysicalBackground hl ρ k m).norm.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa only [U,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hDom x)
  refine ⟨hU,(integral_mono hU hI hDom).trans ?_⟩
  rw [integral_add hF hG,two_mul (Real.exp _)]
  have hcost : 0≤L/W+W*L*d^4+L*d^2 := by unfold L W; positivity
  have hsmall : 0≤L/W+L*d^2 := by unfold L W; positivity
  have hquart : 0≤W*L*d^4 := by unfold L W; positivity
  apply add_le_add (hF'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left C K) hcost)))
  refine hG'.trans (Real.exp_le_exp.mpr ?_)
  apply (mul_le_mul_of_nonneg_right (le_max_right C K) hsmall).trans
  exact mul_le_mul_of_nonneg_left (by linarith only [hquart]) (hK.le.trans (le_max_right _ _))

end NHBandPoisson
