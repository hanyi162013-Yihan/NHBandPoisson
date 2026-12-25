module

public import NHBandPoisson.CrossoverCenterPhysicalMixedTrace
public import NHBandPoisson.CrossoverCenterMixedPinnedGaussian

/-! The mixed part of the physical center trace-log is one scalar
lag contraction between the spatial and angular traces. -/

@[expose] public noncomputable section

open Matrix
open scoped Fin.CommRing

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "G" => ginibreFlatAugmentedSiteEdge (l+1) 0
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverCenterPhysicalMixedLag (h : J) : ℂ :=
  (if h=0 then (2/27)*G⁻¹ (.inr 0) (.inr 0)-(1/54)*G⁻¹ (.inr 1) (.inr 0) else 0)+
  (if h=(-1:J) then (1/27)*G⁻¹ (.inr 0) (.inr 0)+(2/27)*G⁻¹ (.inr 1) (.inr 0) else 0)-
  ((2/9)*crossoverCenterMixedEdgeLag 0 h+(1/27)*crossoverCenterMixedEdgeLag 0 (h+1)-
    (1/27)*crossoverCenterMixedEdgeLag 0 (h+ -1)
    -(1/54)*crossoverCenterMixedEdgeLag 1 h+(2/27)*crossoverCenterMixedEdgeLag 1 (h+1)
    -(1/54)*crossoverCenterMixedEdgeLag (-1) (h+ -1)+(2/27)*crossoverCenterMixedEdgeLag (-1) h)

private def mixedLagPair (a b z : J→ℂ) : ℂ :=
  ∑ h : J,a h*∑ i : J,b i*z (i+h)

private theorem mixedLagPair_shift (a b z : J→ℂ) (d : J) :
    mixedLagPair a (fun i ↦ b (i+d)) z =
      mixedLagPair (fun h ↦ a (h+d)) b z := by
  unfold mixedLagPair
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_addRight]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (-d))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_assoc,neg_add_cancel,add_zero,neg_add_cancel_comm_assoc]

private theorem mixedLagPair_add (a b c z : J→ℂ) :
    mixedLagPair a (fun i ↦ b i+c i) z=mixedLagPair a b z+mixedLagPair a c z := by
  simp only [mixedLagPair,add_mul,Finset.sum_add_distrib,mul_add]

private theorem mixedLagPair_sub (a b c z : J→ℂ) :
    mixedLagPair a (fun i ↦ b i-c i) z=mixedLagPair a b z-mixedLagPair a c z := by
  simp only [mixedLagPair,sub_mul,Finset.sum_sub_distrib,mul_sub]

private theorem mixedLagPair_mul (a b z : J→ℂ) (q : ℂ) :
    mixedLagPair a (fun i ↦ q*b i) z=q*mixedLagPair a b z := by
  simp_rw [mixedLagPair,mul_assoc,← Finset.mul_sum,mul_left_comm (a _) q]
  rw [← Finset.mul_sum]

set_option maxHeartbeats 13000000 in
theorem crossoverCenterPhysicalMixedTraceLog_eq_lag (x : J→X) (Y : J→M) :
    let b (i : J) : ℂ := ((∑ j : F,(x i).1 j:ℝ):ℂ)
    let z (i : J) := ((-Complex.I) • Y i).trace
    crossoverCenterPhysicalMixedTraceLog x Y =
      ∑ h : J,crossoverCenterPhysicalMixedLag h*∑ i : J,b i*z (i+h) := by
  intro b z
  let Q (i : J) := crossoverCenterPhysicalPositiveLocalLinear (x (prev i)) (x i)
  have h (i : J) : (Q i).toBlocks₁₁.trace=(2/27:ℂ)*b (prev i)+(1/27:ℂ)*b i ∧
      (Q i).toBlocks₁₂.trace=-(1/54:ℂ)*b (prev i)+(2/27:ℂ)*b i ∧
      (Q i).toBlocks₂₁.trace=-(1/54:ℂ)*b (prev i)+(2/27:ℂ)*b i ∧
      (Q i).toBlocks₂₂.trace=-(1/27:ℂ)*b (prev i)+(4/27:ℂ)*b i := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := trace_crossoverCenterPhysicalPositiveLocalLinear (x (prev i)) (x i)
    change (Q i).toBlocks₁₁.trace=_ at h₁
    change (Q i).toBlocks₁₂.trace=_ at h₂
    change (Q i).toBlocks₂₁.trace=_ at h₃
    change (Q i).toBlocks₂₂.trace=_ at h₄
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      first | rw [h₁] | rw [h₂] | rw [h₃] | rw [h₄]
      rw [← Finset.sum_div,← Finset.sum_div]
      simp only [b]
      push_cast
      ring
  have h₀ (i : J) : ((Q (next i)).toBlocks₁₁+(Q i).toBlocks₂₂).trace =
      (2/9:ℂ)*b i+(1/27:ℂ)*b (i+1)-(1/27:ℂ)*b (i+ -1) := by
    rw [Matrix.trace_add,(h _).1,(h _).2.2.2,Equiv.symm_apply_apply,← finRotate_apply]
    have hPrev : i+ -1=prev i := by
      apply (next).injective
      rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
    rw [hPrev]
    ring
  have hNext (i : J) : next i=i+1 := finRotate_apply i
  have hPrev (i : J) : prev i=i+ -1 := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,finRotate_apply,add_assoc,neg_add_cancel,add_zero]
  have hR := crossoverCenterPhysicalMixedTraceLog_eq_scalar_lags x Y
  change crossoverCenterPhysicalMixedTraceLog x Y =
    G⁻¹ (.inr 0) (.inr 0)*(∑ i, (Q (next i)).toBlocks₁₁.trace*z i)+
    G⁻¹ (.inr 1) (.inr 0)*(∑ i, (Q (next i)).toBlocks₁₂.trace*z i)-
    (mixedLagPair (crossoverCenterMixedEdgeLag 0) (fun i ↦ ((Q (next i)).toBlocks₁₁+(Q i).toBlocks₂₂).trace) z+
      mixedLagPair (crossoverCenterMixedEdgeLag 1) (fun i ↦ (Q (next i)).toBlocks₁₂.trace) z+
      mixedLagPair (crossoverCenterMixedEdgeLag (-1)) (fun i ↦ (Q i).toBlocks₂₁.trace) z) at hR
  rw [hR,funext h₀]
  simp only [(h _).1,(h _).2.1,(h _).2.2.1,hNext,hPrev,
    mixedLagPair_sub,mixedLagPair_add,mixedLagPair_mul,mixedLagPair_shift]
  unfold crossoverCenterPhysicalMixedLag mixedLagPair
  simp only [add_mul,sub_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_zero,← Finset.mul_sum,mul_assoc]
  rw [show (∑ i : J,b (i+1)*z i)=(∑ i : J,b i*z (i+ -1)) from by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (-1:J))]
    simp only [Equiv.coe_addRight,add_assoc,neg_add_cancel,add_zero]]
  ring

set_option maxHeartbeats 12500000 in
theorem exists_sum_norm_crossoverCenterPhysicalMixedLag_le :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ,3≤l+1 →
      (∑ h : Fin (l+1),‖crossoverCenterPhysicalMixedLag h‖)≤C := by
  obtain ⟨A,s,hA,hs,hs₁,hInv⟩ := exists_crossoverRankOneFlatInverse_entry_geometric (by norm_num : (0:ℝ)<1)
  obtain ⟨B,r,hB,hr,hr₁,hLag⟩ := exists_crossoverCenterMixedEdgeLag_geometric
  let D := B*(2*(1-r)⁻¹)
  have hD : 0<D := by unfold D; positivity
  refine ⟨2*A+7*D,by positivity,?_⟩
  intro l hl
  let J₀ := Fin (l+1)
  let G₀ := ginibreFlatAugmentedSiteEdge (l+1) 0
  let f := crossoverCenterMixedEdgeLag (l:=l)
  let N (g : J₀→ℂ) := ∑ h : J₀,‖g h‖
  have hi (i : J₀) : ‖G₀⁻¹ (.inr i) (.inr 0)‖≤A :=
    (hInv l hl 0 (by simp) false false i 0).trans
      (mul_le_of_le_one_right hA.le (pow_le_one₀ hs.le hs₁.le))
  have hF (d a : J₀) : N (fun h ↦ f d (h+a))≤D := by
    change (∑ h : J₀,‖f d ((Equiv.addRight a) h)‖)≤D
    rw [Equiv.sum_comp (Equiv.addRight a) (fun h ↦ ‖f d h‖)]
    refine (Finset.sum_le_sum fun h _ ↦ hLag l hl d h).trans ?_
    simp only [← Finset.mul_sum]
    simp_rw [cyclicBlockDistance_comm _ (0:J₀)]
    exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le 0 hr.le hr₁) hB.le
  have hF₀ (d : J₀) : N (f d)≤D := by simpa only [add_zero] using hF d 0
  have hAdd (g h : J₀→ℂ) {a b : ℝ} (hg : N g≤a) (hh : N h≤b) :
      N (fun i ↦ g i+h i)≤a+b := by
    unfold N at *
    exact (Finset.sum_le_sum (fun i _ ↦ norm_add_le (g i) (h i))).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hg hh)
  have hSub (g h : J₀→ℂ) {a b : ℝ} (hg : N g≤a) (hh : N h≤b) :
      N (fun i ↦ g i-h i)≤a+b := by
    unfold N at *
    exact (Finset.sum_le_sum (fun i _ ↦ norm_sub_le (g i) (h i))).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hg hh)
  have hMul (c : ℂ) {g : J₀→ℂ} (hc : ‖c‖≤1) (hg : N g≤D) :
      N (fun i ↦ c*g i)≤D := by
    change (∑ i : J₀,‖c*g i‖)≤_
    simp only [norm_mul,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (mul_le_of_le_one_left hD.le hc)
  have hSingle (c : ℂ) (d : J₀) : N (fun h ↦ if h=d then c else 0)=‖c‖ := by
    simp only [N,apply_ite (norm : ℂ→ℝ),norm_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let g₀ := G₀⁻¹ (.inr 0) (.inr 0)
  let g₁ := G₀⁻¹ (.inr 1) (.inr 0)
  have h₀ : N (fun h ↦ if h=0 then (2/27)*g₀-(1/54)*g₁ else 0)≤A := by
    rw [hSingle]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,norm_div,Complex.norm_ofNat,norm_one]
    linarith [hi 0,hi 1]
  have h₁ : N (fun h ↦ if h=(-1:J₀) then (1/27)*g₀+(2/27)*g₁ else 0)≤A := by
    rw [hSingle]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_div,Complex.norm_ofNat,norm_one]
    linarith [hi 0,hi 1]
  have hRest := hAdd _ _
    (hSub _ _
      (hAdd _ _
        (hSub _ _
          (hSub _ _
            (hAdd _ _ (hMul (2/9) (by norm_num [norm_div]) (hF₀ 0))
              (hMul (1/27) (by norm_num [norm_div]) (hF 0 1)))
            (hMul (1/27) (by norm_num [norm_div]) (hF 0 (-1))))
          (hMul (1/54) (by norm_num [norm_div]) (hF₀ 1)))
        (hMul (2/27) (by norm_num [norm_div]) (hF 1 1)))
      (hMul (1/54) (by norm_num [norm_div]) (hF (-1) (-1))))
    (hMul (2/27) (by norm_num [norm_div]) (hF₀ (-1)))
  change N crossoverCenterPhysicalMixedLag≤_
  exact (hSub _ _ (hAdd _ _ h₀ h₁) hRest).trans_eq (by ring)

end NHBandPoisson
