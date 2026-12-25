module

public import NHBandPoisson.CrossoverRankOneReferenceDeterminantNormalLaw
public import NHBandPoisson.CrossoverRankOneReferenceEnergyMoments

/-! The regular determinant times the normalized physical normal
factor has an exponential energy bound on the regular chart. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology ProbabilityTheory

namespace NHBandPoisson

theorem exists_crossoverRankOneRegularDeterminantNormal_norm_le_exp {δ : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) :
    ∃ ε r C : ℝ, 0<ε ∧ 0<r ∧ r<1 ∧ 0<C ∧ ∃ N : ℕ,
      ∀ k≥N, ∀ l : ℕ, 3≤l+1 → ∀ a : ℂ, δ≤1-‖a‖^2 →
      ∀ (b y : Fin (l+1) → ℝ) (m : ℤ), (∑ i, b i)=0 → (∑ i, y i)=2*Real.pi*(m:ℝ) →
      (∀ i, |b i|+|y i|≤ε) →
      let D := crossoverRankOneRegularSiteEdge b y (crossoverRankOneFiniteRegularMean k a y) a
      let D₀ := ginibreFlatAugmentedSiteEdge (l+1) a
      ‖(D.det/D₀.det)*crossoverRankOnePhysicalNormalFactor a b y D‖≤
        C*crossoverRankOnePhysicalReciprocalJacobian b*
          Real.exp (C*((∑ i, ((b i)^2+(y i)^2))+((l+1:ℕ):ℝ)*r^(k+1))) := by
  obtain ⟨ε₁,r₁,A,hε₁,hr₁,hr₁',hA,N₁,H₁⟩ :=
    exists_crossoverRankOneRegularDeterminant_winding_expansion hδ hδ₁
  obtain ⟨ε₂,r₂,B,hε₂,hr₂,hr₂',hB,N₂,H₂⟩ :=
    exists_norm_crossoverRankOneFinitePhysicalNormalFactor_sub_overlap_le hδ hδ₁
  obtain ⟨K,hK,HK⟩ := exists_norm_crossoverRankOneRegularQuadraticTrace_le hδ
  let ε := min 1 (min ε₁ ε₂)
  let C := 1+2*B+3*K+A
  have hε : 0<ε := lt_min zero_lt_one (lt_min hε₁ hε₂)
  have hε₁' : ε≤ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂' : ε≤ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,r₁,C,hε,hr₁,hr₁',by unfold C; positivity,max N₁ N₂,?_⟩
  intro k hWidth l hL a ha b y m hb hy hSmall D D₀
  let E := ∑ i, ((b i)^2+(y i)^2)
  let Q := crossoverRankOneRegularQuadraticTrace a b y
  let J := crossoverRankOnePhysicalReciprocalJacobian b
  have hE : 0≤E := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hJ : 0≤J := crossoverRankOnePhysicalReciprocalJacobian_nonneg b
  have hQ : ‖Q‖≤3*K*E :=
    (HK l a ha b y).trans <| (mul_le_mul_of_nonneg_left
      (sum_sq_norm_crossoverRankOneLocalIncrement_le b y) hK).trans_eq (by unfold E; ring)
  have hSmall' (i : Fin (l+1)) : |b i|≤ε ∧ |y i|≤ε :=
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hSmall i),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hSmall i)⟩
  obtain ⟨e,he,hErr⟩ := H₁ k ((le_max_left _ _).trans hWidth) l hL a ha b y m hb hy hε.le hε₁' hSmall'
  change D.det/D₀.det=(-1:ℂ)^m*Complex.exp (Q+e) at he
  change ‖e‖≤A*(ε*E+((l+1:ℕ):ℝ)*r₁^(k+1)) at hErr
  have hR : ‖D.det/D₀.det‖≤Real.exp (C*(E+((l+1:ℕ):ℝ)*r₁^(k+1))) := by
    rw [he,norm_mul,norm_zpow,norm_neg,norm_one,_root_.one_zpow,one_mul,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hQE := (Complex.re_le_norm (Q+e)).trans (norm_add_le Q e)
    refine hQE.trans ((add_le_add hQ hErr).trans ?_)
    have hεE : ε*E≤E := (mul_le_mul_of_nonneg_right (min_le_left _ _) hE).trans_eq (one_mul _)
    have hRad : 0≤((l+1:ℕ):ℝ)*r₁^(k+1) := by positivity
    unfold C
    nlinarith only [hεE,hE,hRad,hA,hB,hK,mul_nonneg hA.le (sub_nonneg.mpr hεE),
      mul_nonneg hK hRad,mul_nonneg hB.le (add_nonneg hE hRad)]
  have hN := H₂ k ((le_max_right _ _).trans hWidth) l hL a ha b y m hb hy hε.le hε₂' hSmall
  let F := crossoverRankOnePhysicalNormalFactor a b y D
  let V := crossoverRankOnePhysicalSpatialOverlap b y
  change ‖F-V‖≤B*J*(ε+r₂^(k+1)) at hN
  have hF : ‖F‖≤C*J := by
    have hPow : r₂^(k+1)≤1 := pow_le_one₀ hr₂.le hr₂'.le
    calc
      _ ≤ ‖F-V‖+‖V‖ := by simpa only [sub_add_cancel] using norm_add_le (F-V) V
      _ ≤ B*J*(ε+r₂^(k+1))+J := add_le_add hN (norm_crossoverRankOnePhysicalSpatialOverlap_le b y)
      _ ≤ B*J*2+J := by gcongr; linarith only [min_le_left (1:ℝ) (min ε₁ ε₂),hPow]
      _ ≤ C*J := by
        unfold C
        nlinarith only [mul_nonneg hK hJ,mul_nonneg hA.le hJ]
  change ‖(D.det/D₀.det)*F‖≤_
  rw [norm_mul]
  exact (mul_le_mul hR hF (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

variable {l : ℕ}
local notation "J" => Fin (l+1)

def crossoverRankOneMixedRegularChartReference (ε : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) :
    Set ((J → ℝ)×(J → ℝ)) :=
  {x | let b := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.1
       let y i := crossoverRankOneScalarReference (‖z‖^2) ((k+1:ℕ):ℝ) x.2 i+
         crossoverRankOneWindingMean (l+1) m
       ∀ i, |b i|+|y i|≤ε}

theorem measurableSet_crossoverRankOneMixedRegularChartReference (ε : ℝ) (k : ℕ) (a z : ℂ) (m : ℤ) :
    MeasurableSet (crossoverRankOneMixedRegularChartReference (l:=l) ε k a z m) := by
  let B := crossoverRankOneScalarReference (l:=l) (‖a‖^2) ((k+1:ℕ):ℝ)
  let Y := crossoverRankOneScalarReference (l:=l) (‖z‖^2) ((k+1:ℕ):ℝ)
  let t := crossoverRankOneWindingMean (l+1) m
  have hB := continuous_crossoverRankOneScalarReference (l:=l) (‖a‖^2) ((k+1:ℕ):ℝ)
  have hY := continuous_crossoverRankOneScalarReference (l:=l) (‖z‖^2) ((k+1:ℕ):ℝ)
  change MeasurableSet {x : (J → ℝ)×(J → ℝ) | ∀ i, |B x.1 i|+|Y x.2 i+t|≤ε}
  rw [show {x : (J → ℝ)×(J → ℝ) | ∀ i, |B x.1 i|+|Y x.2 i+t|≤ε} =
      ⋂ i : J, {x | |B x.1 i|+|Y x.2 i+t|≤ε} by ext x; simp]
  apply MeasurableSet.iInter
  intro i
  refine measurableSet_le ?_ measurable_const
  exact (((continuous_apply i).comp (hB.comp continuous_fst)).abs.add
    ((((continuous_apply i).comp (hY.comp continuous_snd)).add_const t).abs)).measurable

def crossoverRankOneRegularChartReference (ε : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    Set ((J → ℝ)×(J → ℝ)) :=
  {x | let b := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.1
       let y i := crossoverRankOneScalarReference (‖a‖^2) ((k+1:ℕ):ℝ) x.2 i+
         crossoverRankOneWindingMean (l+1) m
       ∀ i, |b i|+|y i|≤ε}

theorem measurableSet_crossoverRankOneRegularChartReference (ε : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    MeasurableSet (crossoverRankOneRegularChartReference (l:=l) ε k a m) :=
  measurableSet_crossoverRankOneMixedRegularChartReference ε k a a m

def crossoverRankOneCutDeterminantNormal (ε : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    ((J → ℝ)×(J → ℝ)) → ℂ :=
  (crossoverRankOneRegularChartReference ε k a m).indicator
    (fun x ↦ crossoverRankOneFiniteRegularDeterminantRatioReference k a m x*
      crossoverRankOneFiniteNormalFactorReference k a m x)

theorem measurable_crossoverRankOneCutDeterminantNormal (hL : 3≤l+1) (ε : ℝ) (k : ℕ) (a : ℂ) (m : ℤ) :
    Measurable (crossoverRankOneCutDeterminantNormal (l:=l) ε k a m) :=
  ((measurable_crossoverRankOneFiniteRegularDeterminantRatioReference hL k a m).mul
    (measurable_crossoverRankOneFiniteNormalFactorReference hL k a m)).indicator
      (measurableSet_crossoverRankOneRegularChartReference ε k a m)

set_option maxHeartbeats 2500000 in
theorem exists_integral_norm_pow_crossoverRankOneCutDeterminantNormal_le
    {δ A : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (hA : 0<A) (p : ℕ) :
    ∃ ε C K : ℝ, 0<ε ∧ 0<C ∧ 0<K ∧ ∃ N : ℕ, ∀ k≥N,
      ∀ l : ℕ, 3≤l+1 → ((l+1:ℕ):ℝ)/((k+1:ℕ):ℝ)≤A →
      ∀ a : ℂ, δ≤1-‖a‖^2 → ∀ m : ℤ,
      let ν := Measure.pi (fun _ : Fin (l+1) ↦ gaussianReal 0 1)
      let V (x : (Fin (l+1) → ℝ)×(Fin (l+1) → ℝ)) :=
        ‖crossoverRankOneCutDeterminantNormal (l:=l) ε k a m x‖^p
      Integrable V (ν.prod ν) ∧
        (∫ x, V x ∂ν.prod ν)≤K*Real.exp (C*((l+1:ℕ):ℝ)*(crossoverRankOneWindingMean (l+1) m)^2) := by
  obtain ⟨ε,r,B,hε,hr,hr',hB,N,H⟩ := exists_crossoverRankOneRegularDeterminantNormal_norm_le_exp hδ hδ₁
  obtain ⟨KJ,hKJ,HJ⟩ := exists_integral_pow_crossoverRankOnePhysicalReciprocalJacobian_le hδ hδ₁ hA (2*p)
  let P := 24/δ^2
  let s := 2*((p:ℝ)+1)*B
  let M := B^p*Real.exp ((p:ℝ)*B)/2
  let K := M*(KJ+Real.exp (8*s*P^2*A))
  have hP : 0≤P := by unfold P; positivity
  have hs : 0<s := by unfold s; positivity
  have hM : 0<M := by unfold M; positivity
  have hK : 0<K := by unfold K; positivity
  have hRad := (tendsto_crossoverRadialGeometricWidth id tendsto_id hr hr').const_mul A
  rw [mul_zero] at hRad
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (hRad.eventually_lt_const zero_lt_one)
  have hW : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) tendsto_id)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.1 (hW.eventually_ge_atTop (4*s*P^2))
  refine ⟨ε,s,K,hε,hs,hK,max N (max N₁ N₂),?_⟩
  intro k hk l hL hAsp a ha m ν V
  let W := ((k+1:ℕ):ℝ)
  let L := l+1
  let q := ‖a‖^2
  let t := crossoverRankOneWindingMean L m
  let w := crossoverScalarARWeight q L
  let w' := crossoverPinnedScalarFilter L w
  let S := ∑ j ∈ Finset.range L, |w' j|
  let E := crossoverRankOneReferenceEnergy (L:=L) w' W t
  let Ω := (Fin L → ℝ)×(Fin L → ℝ)
  let μ := ν.prod ν
  let F (x : Fin L → ℝ) := crossoverRankOnePhysicalReciprocalJacobian (crossoverRankOneScalarReference q W x)
  let F₂ (x : Ω) := F x.1^(2*p)
  let G (x : Ω) := Real.exp (s*E x)
  have hW₀ : 0<W := by unfold W; positivity
  have hL₀ : 0<(L:ℝ) := by unfold L; positivity
  have hq : q≤1-δ := by unfold q; linarith only [ha]
  have hS : S≤P := by
    have h := sum_abs_crossoverScalarARWeight_tail_le (sq_nonneg ‖a‖) hδ hδ₁ hq (Nat.succ_pos l) (Nat.zero_le L)
    rw [Nat.Ico_zero_eq_range,pow_zero,mul_one] at h
    exact (sum_abs_crossoverPinnedScalarFilter_le (Nat.succ_pos l) w).trans
      ((mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by unfold P; ring))
  have hS₂ : S^2≤P^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS 2
  have hSmall : s*S^2/W≤1/4 := (div_le_iff₀ hW₀).mpr (by
    have h := hN₂ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
    change 4*s*P^2≤W at h
    linarith only [h,mul_le_mul_of_nonneg_left hS₂ hs.le])
  have hGeom : (L:ℝ)*r^(k+1)≤1 := by
    have h := hN₁ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
    change A*(W*r^(k+1))<1 at h
    calc
      _ ≤ (A*W)*r^(k+1) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hW₀).mp hAsp) (pow_nonneg hr.le _)
      _ ≤ _ := by simpa only [mul_assoc] using h.le
  have hFI₁ := HJ (l:=l) (by omega) (sq_nonneg ‖a‖) hq hW₀ hAsp
  have hFI : Integrable F₂ μ := hFI₁.1.comp_fst ν
  have hFInt : (∫ x, F₂ x ∂μ)≤KJ := by
    change (∫ x : Ω, F x.1^(2*p) ∂ν.prod ν)≤KJ
    rw [integral_fun_fst (μ:=ν) (ν:=ν) (fun x ↦ F x^(2*p)),probReal_univ,one_smul]
    exact hFI₁.2
  let : NeZero L := ⟨by unfold L; omega⟩
  have hGI := integrable_and_integral_exp_crossoverRankOneReferenceEnergy_le (L:=L) w hW₀ hs.le t hSmall
  have hGInt : (∫ x, G x ∂μ)≤Real.exp (s*(L:ℝ)*t^2)*Real.exp (8*s*P^2*A) := by
    rw [← Real.exp_add]
    refine hGI.2.trans (Real.exp_le_exp.mpr ?_)
    apply add_le_add_right
    calc
      _ = 8*s*S^2*((L:ℝ)/W) := by ring
      _ ≤ _ := by gcongr
  have hV (x : Ω) : V x≤M*(F₂ x+G x) := by
    let b := crossoverRankOneScalarReference q W x.1
    let y (i : Fin L) := crossoverRankOneScalarReference q W x.2 i+t
    by_cases hx : x∈crossoverRankOneRegularChartReference ε k a m
    · have h := H k ((le_max_left _ _).trans hk) l hL a ha b y m
        (sum_crossoverRankOneScalarReference _ _ _)
        (sum_crossoverRankOneReferenceIncrement_winding _ _ _ _) hx
      have h₁ : ‖crossoverRankOneCutDeterminantNormal ε k a m x‖≤
          B*F x.1*Real.exp (B*(E x+1)) := by
        rw [crossoverRankOneCutDeterminantNormal,Set.indicator_of_mem hx]
        have hEE : (∑ i, ((b i)^2+(y i)^2))=E x := rfl
        rw [hEE] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr))
          (mul_nonneg hB.le (crossoverRankOnePhysicalReciprocalJacobian_nonneg b)))
      have h₂ : V x≤B^p*Real.exp ((p:ℝ)*B)*
          (F x.1^p*Real.exp ((p:ℝ)*B*E x)) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h₁ p).trans_eq ?_
        rw [mul_pow,mul_pow,← Real.exp_nat_mul,show (p:ℝ)*(B*(E x+1))=
          (p:ℝ)*B+(p:ℝ)*B*E x by ring,Real.exp_add]
        ring
      have hEN : 0≤E x := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hg : (Real.exp ((p:ℝ)*B*E x))^2≤G x := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        unfold s
        push_cast
        nlinarith only [mul_nonneg hB.le hEN]
      have hSq : (F x.1^p)^2=F₂ x := by rw [← pow_mul,mul_comm]
      have hAM : 2*(F x.1^p*Real.exp ((p:ℝ)*B*E x))≤F₂ x+G x := by
        nlinarith only [sq_nonneg (F x.1^p-Real.exp ((p:ℝ)*B*E x)),hSq,hg]
      refine h₂.trans ?_
      calc
        _ ≤ B^p*Real.exp ((p:ℝ)*B)*((F₂ x+G x)/2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using hAM)
        _ = _ := by unfold M; ring
    · have h₀ : V x=‖(0:ℂ)‖^p := by
        unfold V crossoverRankOneCutDeterminantNormal
        rw [Set.indicator_of_notMem hx]
      cases p with
      | zero =>
        have hG : 1≤G x := Real.one_le_exp (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ ↦ by positivity))
        change M*(F₂ x+G x)≥1
        simp only [F₂, mul_zero, pow_zero, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, M]
        linarith only [hG]
      | succ p =>
        rw [h₀,norm_zero,zero_pow (Nat.succ_ne_zero _)]
        exact mul_nonneg hM.le (add_nonneg
          (pow_nonneg (crossoverRankOnePhysicalReciprocalJacobian_nonneg _) _) (Real.exp_nonneg _))
  have hMdom : Integrable (fun x ↦ M*(F₂ x+G x)) μ := (hFI.add hGI.1).const_mul M
  have hVM : AEStronglyMeasurable V μ :=
    ((measurable_crossoverRankOneCutDeterminantNormal hL ε k a m).norm.pow_const p).aestronglyMeasurable
  have hVI : Integrable V μ := hMdom.mono' hVM (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hV x)
  refine ⟨hVI,(integral_mono hVI hMdom hV).trans ?_⟩
  rw [integral_const_mul,integral_add hFI hGI.1]
  calc
    _ ≤ M*(KJ+Real.exp (s*(L:ℝ)*t^2)*Real.exp (8*s*P^2*A)) :=
      mul_le_mul_of_nonneg_left (add_le_add hFInt hGInt) hM.le
    _ ≤ K*Real.exp (s*(L:ℝ)*t^2) := by
      have h₁ : 1≤Real.exp (s*(L:ℝ)*t^2) := Real.one_le_exp (by positivity)
      unfold K
      nlinarith only [mul_nonneg (mul_nonneg hM.le hKJ.le) (sub_nonneg.mpr h₁)]

end NHBandPoisson
