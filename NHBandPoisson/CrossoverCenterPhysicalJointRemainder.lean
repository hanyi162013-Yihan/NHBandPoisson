module

public import NHBandPoisson.CrossoverCenterAngularChartEnergy
public import NHBandPoisson.CrossoverCenterPositiveFrameCoordinateMoments
public import NHBandPoisson.CrossoverCenterPhysicalSignedDeterminant

/-! Uniform quadratic energy on the independent references makes the
joint physical determinant's cubic error vanish on moving chart cutoffs. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "X[" k "]" => HermitianMatrixCoordinates (k+1)
local notation "Pair[" l "," k "]" => (Fin l→X[k])×(J[l]→X[k])

theorem l2_norm_le_rank_mul_ginibreMatrixOperatorNorm {k : ℕ} (Y : M[k]) :
    ‖Y‖≤(k+1:ℝ)*ginibreMatrixOperatorNorm Y := by
  have h₀ : 0≤ginibreMatrixOperatorNorm Y := by rw [ginibreMatrixOperatorNorm_eq]; exact NNReal.coe_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (sq_norm_ginibreL2Operator_le_frobenius Y).trans ?_
  unfold ginibreComplexFrobeniusSq
  calc
    _ ≤ ∑ _ : Fin (k+1), ∑ _ : Fin (k+1), (ginibreMatrixOperatorNorm Y)^2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_ginibreMatrixOperatorNorm Y _ _) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring

def crossoverCenterJointChartSize {k l : ℕ} (Y : J[l]→M[k])
    (z : Pair[l,k]) (i : J[l]) : ℝ :=
  (k+1:ℝ)*ginibreMatrixOperatorNorm (Y i)+crossoverCenterClosedFrameSize z ((finRotate (l+1)).symm i)+
    crossoverCenterClosedFrameSize z i+crossoverCenterClosedFrameSize z (finRotate (l+1) i)

theorem crossoverCenterJointChartSize_bounds {k l : ℕ} (Y : J[l]→M[k]) (z : Pair[l,k]) (i : J[l]) :
    0≤crossoverCenterJointChartSize Y z i ∧ ‖Y i‖≤crossoverCenterJointChartSize Y z i ∧
      crossoverCenterClosedFrameSize z ((finRotate (l+1)).symm i)≤crossoverCenterJointChartSize Y z i ∧
      crossoverCenterClosedFrameSize z i≤crossoverCenterJointChartSize Y z i ∧
      crossoverCenterClosedFrameSize z (finRotate (l+1) i)≤crossoverCenterJointChartSize Y z i := by
  have h₀ : 0≤(k+1:ℝ)*ginibreMatrixOperatorNorm (Y i) := by
    rw [ginibreMatrixOperatorNorm_eq]
    positivity
  have hY := l2_norm_le_rank_mul_ginibreMatrixOperatorNorm (Y i)
  have h₁ := crossoverCenterClosedFrameSize_nonneg z ((finRotate (l+1)).symm i)
  have h₂ := crossoverCenterClosedFrameSize_nonneg z i
  have h₃ := crossoverCenterClosedFrameSize_nonneg z (finRotate (l+1) i)
  unfold crossoverCenterJointChartSize
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem sum_sq_crossoverCenterJointChartSize_le {k l : ℕ} (Y : J[l]→M[k]) (z : Pair[l,k]) :
    (∑ i,(crossoverCenterJointChartSize Y z i)^2)≤
      4*((k+1:ℝ)^2*(∑ i,(ginibreMatrixOperatorNorm (Y i))^2)+
        3*(∑ i,(crossoverCenterClosedFrameSize z i)^2)) := by
  let p := finRotate (l+1)
  let u (i : J[l]) := (k+1:ℝ)*ginibreMatrixOperatorNorm (Y i)
  let v (i : J[l]) := crossoverCenterClosedFrameSize z i
  have h (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  calc
    _ ≤ ∑ i : J[l],4*((u i)^2+(v (p.symm i))^2+(v i)^2+(v (p i))^2) :=
      Finset.sum_le_sum fun i _ ↦ h _ _ _ _
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,
        Equiv.sum_comp p (fun i ↦ (v i)^2),Equiv.sum_comp p.symm (fun i ↦ (v i)^2)]
      simp only [u,mul_pow,← Finset.mul_sum]
      change 4*(_+(∑ i,(v i)^2)+(∑ i,(v i)^2)+(∑ i,(v i)^2))=
        4*(_+3*(∑ i,(v i)^2))
      ring

set_option maxHeartbeats 9500000 in
theorem exists_tendsto_measureReal_crossoverCenterPhysicalJointRemainder
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (k : ℕ) (l : ℕ→ℕ) (hl : Tendsto l atTop atTop) (W : ℕ→ℝ)
    (hW : ∀ n,0<W n) (hWidth : Tendsto W atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ))
    (Y : ∀ n,Ω n→J[l n]→M[k]) (R : ℕ→ℝ) (hR : ∀ n,0≤R n) (hR₀ : Tendsto R atTop (𝓝 0))
    (hYClip : Tendsto (fun n ↦ (ν n).real {ω | ∃ i,R n<ginibreMatrixOperatorNorm (Y n ω i)}) atTop (𝓝 0))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ ∑ i,(ginibreMatrixOperatorNorm (Y n ω i))^2) (ν n) ∧
      (∫ ω,∑ i,(ginibreMatrixOperatorNorm (Y n ω i))^2 ∂ν n)≤B) :
    let ρ n := crossoverHierarchicalFrameCoupling (l n) 0 (W n) (k+1)
    let μ n := (ν n).prod (ρ n)
    let r n (z : Ω n×Pair[l n,k]) := crossoverCenterJointChartSize (Y n z.1) z.2
    ∃ S : ℕ→ℝ, (∀ n,0≤S n) ∧ Tendsto S atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μ n).real {z | ∃ i,S n<r n z i}) atTop (𝓝 0) ∧
      ∀ ε>0, Tendsto (fun n ↦ (μ n).real {z | ε<S n*∑ i,(r n z i)^2}) atTop (𝓝 0) := by
  intro ρ μ r
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦
    isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) 0 (W n)
      (ginibreCyclicComplexRowCovariance_bounds (q:=0) (δ:=1) le_rfl zero_lt_one (by norm_num) (hW n) (l n)).1
      (k+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (ρ n)))
  obtain ⟨P,C,hP,hP₀,_,hXClip,hXEnergy⟩ :=
    exists_crossoverCenterClosedFrame_clip_and_energy k l hl W hW hWidth hτ hRatio
  let d := (k+1:ℝ)
  have hd : 0≤d := by unfold d; positivity
  let S n := d*R n+3*P n
  have hS (n : ℕ) : 0≤S n := add_nonneg (mul_nonneg hd (hR n)) (mul_nonneg (by norm_num) (hP n))
  have hS₀ : Tendsto S atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hR₀.const_mul d).add (hP₀.const_mul 3)
  refine ⟨S,hS,hS₀,?_,?_⟩
  · have hExit := hYClip.add hXClip
    simp only [add_zero] at hExit
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hExit
    let E : Set (Ω n) := {ω | ∃ i,R n<ginibreMatrixOperatorNorm (Y n ω i)}
    let F : Set (Pair[l n,k]) := {x | ∃ i,P n<crossoverCenterClosedFrameSize x i}
    have hSub : {z | ∃ i,S n<r n z i}⊆(E×ˢuniv)∪(univ×ˢF) := by
      rintro z ⟨i,hi⟩
      by_contra hz
      have hY (j : J[l n]) : ginibreMatrixOperatorNorm (Y n z.1 j)≤R n := le_of_not_gt fun h ↦
        hz (Or.inl ⟨⟨j,h⟩,mem_univ _⟩)
      have hX (j : J[l n]) : crossoverCenterClosedFrameSize z.2 j≤P n := le_of_not_gt fun h ↦
        hz (Or.inr ⟨mem_univ _,⟨j,h⟩⟩)
      have h := mul_le_mul_of_nonneg_left (hY i) hd
      change S n<crossoverCenterJointChartSize (Y n z.1) z.2 i at hi
      unfold crossoverCenterJointChartSize at hi
      dsimp only [S] at hi
      linarith only [hi,h,hX i,hX ((finRotate (l n+1)).symm i),hX (finRotate (l n+1) i)]
    refine (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans_eq ?_)
    change (((ν n).prod (ρ n)).real (E×ˢuniv))+(((ν n).prod (ρ n)).real (univ×ˢF))=_
    rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,mul_one,one_mul]
  · intro ε hε
    let H := 4*(d^2*B+3*C)
    have hLim : Tendsto (fun n ↦ (H/ε)*S n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hS₀.const_mul (H/ε)
    refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hLim
    filter_upwards [hEnergy,hXEnergy] with n hE hX
    let U (ω : Ω n) := ∑ i,(ginibreMatrixOperatorNorm (Y n ω i))^2
    let V (x : Pair[l n,k]) := ∑ i,(crossoverCenterClosedFrameSize x i)^2
    let F (z : Ω n×Pair[l n,k]) := 4*(d^2*U z.1+3*V z.2)
    have hU : Integrable U (ν n) := hE.1
    have hV : Integrable V (ρ n) := hX.1
    have hMU : MeasurePreserving (Prod.fst : Ω n×Pair[l n,k]→Ω n) (μ n) (ν n) := measurePreserving_fst
    have hMV : MeasurePreserving (Prod.snd : Ω n×Pair[l n,k]→Pair[l n,k]) (μ n) (ρ n) := measurePreserving_snd
    have hUI := hMU.integrable_comp_of_integrable hU
    have hVI := hMV.integrable_comp_of_integrable hV
    have hFI : Integrable F (μ n) := ((hUI.const_mul (d^2)).add (hVI.const_mul 3)).const_mul 4
    have hF₀ (z : Ω n×Pair[l n,k]) : 0≤F z := by
      have hU₀ : 0≤U z.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hV₀ : 0≤V z.2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      unfold F
      positivity
    have hUM : (∫ z,(U ∘ Prod.fst) z ∂μ n)=(∫ ω,U ω ∂ν n) := by
      have hm : AEStronglyMeasurable U ((μ n).map Prod.fst) :=
        hMU.map_eq.symm ▸ hU.aestronglyMeasurable
      have h := integral_map hMU.measurable.aemeasurable hm
      simpa only [Function.comp_apply,hMU.map_eq] using h.symm
    have hVM : (∫ z,(V ∘ Prod.snd) z ∂μ n)=(∫ x,V x ∂ρ n) := by
      have hm : AEStronglyMeasurable V ((μ n).map Prod.snd) :=
        hMV.map_eq.symm ▸ hV.aestronglyMeasurable
      have h := integral_map hMV.measurable.aemeasurable hm
      simpa only [Function.comp_apply,hMV.map_eq] using h.symm
    have hFM : (∫ z,F z ∂μ n)≤H := by
      unfold F
      change (∫ z,4*(d^2*(U ∘ Prod.fst) z+3*(V ∘ Prod.snd) z) ∂μ n)≤H
      rw [integral_const_mul,integral_add (hUI.const_mul _) (hVI.const_mul _),
        integral_const_mul,integral_const_mul,hUM,hVM]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hE.2 (sq_nonneg d))
          (mul_le_mul_of_nonneg_left hX.2 (by norm_num))) (by norm_num)
    have hSub : {z | ε<S n*∑ i,(r n z i)^2}⊆{z | ε≤S n*F z} := by
      intro z hz
      exact (show ε<S n*∑ i,(r n z i)^2 from hz).le.trans
        (mul_le_mul_of_nonneg_left (sum_sq_crossoverCenterJointChartSize_le (Y n z.1) z.2) (hS n))
    refine (measureReal_mono hSub).trans ?_
    have hMark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun z ↦ mul_nonneg (hS n) (hF₀ z)) (hFI.const_mul (S n)) ε
    rw [mul_comm ε] at hMark
    have hMark' := hMark.trans (show (∫ z,S n*F z ∂μ n)≤S n*H from by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hFM (hS n))
    exact ((le_div_iff₀ hε).mpr hMark').trans_eq (by ring)

end NHBandPoisson
