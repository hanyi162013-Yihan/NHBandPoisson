module

public import NHBandPoisson.CrossoverBulkMixedContourBound

/-! The signed mixed contour term is controlled by the ordinary bulk
angular weight and one small factor for every interpolation defect. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "U[" k "]" => ComplexUnitary F[k]
local notation "Node[" k "]" => (F[k]×F[k]→Fin ((k+1)*(k+1)+1))

set_option maxHeartbeats 11000000 in
theorem exists_crossoverBulkContourSectorMajorant_le (k p : ℕ)
    {r A B H qMax V B₀ : ℝ} (hr : 0<r) (hA : 0≤A) (hB : 0≤B) (hrq : r≤1-qMax)
    (hqMax : 0≤qMax) (hqMax₁ : qMax<1) (hV : 0≤V) (hB₀ : 0≤B₀) :
    ∃ W₀ : ℕ, ∃ q₀ ρ₀ c C K L₀ T β C₀ σ : ℝ,
      0<q₀ ∧ 0<ρ₀ ∧ 0<c ∧ c≤(1-qMax)/36 ∧ 0<C ∧ 1≤K ∧ 0≤L₀ ∧
      0<T ∧ 0<β ∧ 0<C₀ ∧ 0<σ ∧
      ∀ {l n : ℕ}, 3≤l+1 → W₀≤k+1+n → (l+1:ℝ)/(k+1+n:ℕ)≤H →
      ∀ (s : ℂ) (d : F[k]→ℂ) (Y : J[l]→U[k]) (D D₀ : Finset J[l])
        (ε e ρ v : ℝ), ‖s‖^2≤qMax → ‖d‖≤V → (Matrix.diagonal d).trace=0 →
        (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q₀) →
        0≤ε → 0≤e → e^2≤qMax → e≤‖s‖+V*ε →
        (((k+1)+n:ℕ):ℝ)*ε≤B₀ → (((k+1)+n:ℕ):ℝ)*(l+1:ℝ)*ε^2≤1 →
        0≤ρ → ρ≤ρ₀ → V*ε≤ρ → 1≤v →
      let w : ℝ := (k+1+n:ℕ)
      let z (j : F[k]) := s+(ε:ℂ)*d j
      let q := ‖s‖^2
      let a := crossoverCompactDamagedPairSet D
      let g := Finset.univ \ a
      let θ := ginibreWishartTiltMass w (k+1) n
      let G := ∑ i,ginibreRingAngularGap Y i
      let P (E : Finset J[l]) := ENNReal.ofReal
        ((Real.exp L₀*(v*K)^p)^((a∪D₀∪E).card) * (T*Real.exp (-β*w))^E.card)
      (∀ j,‖z j‖≤e) → D₀⊆g →
      ∀ (f : (J[l]→M[k])→ℂ), Measurable f → ∀ M₀ : ℝ≥0∞,M₀≠⊤ →
      (∀ R, ‖f R‖ₑ ≤ M₀*crossoverBulkRadialDeterminantWeight r A B v p
        (fun i ↦ R i+q • (1:M[k]))) →
      (∀ i∈g,IsUnit (ginibreRingAngularLower Y i).det) ∧
      ‖crossoverBulkMixedContourSector w n z Y g D₀ f‖ₑ ≤
        (θ^(l+1)*ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ)))) *
        ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight a n q c Y *
          Real.exp (C*(1+(D.card:ℝ))+C*G+C*((l+1:ℝ)*ρ))) *
        (M₀*ENNReal.ofReal C*(ENNReal.ofReal (C₀*Real.exp (-σ*w)))^D₀.card*∑ E : Finset J[l],P E) := by
  obtain ⟨W₁,C₁,K,L₀,T,β,hC₁,hK,hL₀,hT,hβ,HMixed⟩ :=
    exists_lintegral_crossoverBulkMixedSectorEnvelope_le k p hr hA hB (H:=H) hrq
  obtain ⟨b,σ,C₀,hb,hσ,hC₀,HGrid⟩ :=
    exists_crossoverRadialContourGridWeight_total_le (k:=k+1) (p:=(k+1)*(k+1))
      (Nat.succ_pos k) hqMax hqMax₁
  let r' := min r (2*b)
  have hr' : 0<r' := lt_min hr (by positivity)
  obtain ⟨q₁,ρ₀,G₁,hq₁,hρ₀,hG₁,HShift⟩ := exists_crossoverBulk_radialShift_bounds_on_step_sector k hr'
  obtain ⟨q₂,G₂,hq₂,hG₂,HPref⟩ := exists_crossoverBulkAngularSectorPrefactor_le k hV hB₀
  let C := 1+C₁+G₂+(A+2*B)*G₁
  let cRate := ginibreRingRadialAngularRate (k+1) (r/2) qMax
  let c := min ((1-qMax)/36) (min cRate (β/(8*(k+1:ℝ)^2)))
  have hRate : 0<cRate := by unfold cRate ginibreRingRadialAngularRate; positivity
  have hc : 0<c := lt_min (div_pos (sub_pos.mpr hqMax₁) (by norm_num))
    (lt_min hRate (by positivity))
  have hc₁ : c≤cRate := (min_le_right _ _).trans (min_le_left _ _)
  have hcβ : c*(8*(k+1:ℝ)^2)≤β :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let W₀ := max W₁ (4*((k+1)*(k+1)*((k+1)*(k+1))))
  refine ⟨W₀,min q₁ q₂, min ρ₀ 1,c,C,K,L₀,T,β,C₀,σ,lt_min hq₁ hq₂,
    lt_min hρ₀ zero_lt_one,hc,min_le_left _ _,by unfold C; positivity,
    hK,hL₀,hT,hβ,hC₀,hσ,?_⟩
  intro l n hL hW hAspect s d Y D D₀ ε e ρ v hs hd hTrace hStep hε he heq he'
    hε₁ hε₂ hρ hρ₀' hρ' hv w z q a g θ G P hz hD₀ f hf M₀ hM₀ hM
  classical
  let ξ := ginibreRingRadialShift z Y
  let η (i : J[l]) := q • (1:M[k])-ξ i
  let L := A*(∑ i∈g,|(η i).trace.re|)+2*B*(∑ i∈g,‖η i‖^2)
  let N₀ := θ^(l+1)*ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*q*(l+1:ℝ)))
  let θ₀ := ENNReal.ofReal (C₀*Real.exp (-σ*w))
  let N₁ := ∏ i∈a,θ*ENNReal.ofReal (Real.exp (w*(k+1:ℝ)*e^2-c*(n:ℝ)*ginibreRingAngularGap Y i))
  let Q := ‖∏ i∈g,crossoverBulkRegularRadialSitePrefactor w n z Y i‖ₑ
  have hs₁ : ‖s‖≤1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hs,hqMax₁])
  have he₁ : e≤1 := (sq_le_sq₀ he zero_le_one).mp (by linarith only [heq,hqMax₁])
  have hz₁ (i : F[k]) : ‖z i‖≤1 := (hz i).trans he₁
  have hρ₁ : ρ≤1 := hρ₀'.trans (min_le_right _ _)
  have hzρ (i : F[k]) : ‖z i-s‖≤ρ := by
    have hi : ‖d i‖≤V := (norm_le_pi_norm d i).trans hd
    unfold z
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hε,mul_comm ε]
    exact (mul_le_mul_of_nonneg_right hi hε).trans hρ'
  have hStep' (i : J[l]) (hi : i∉D) := hStep i hi
  have HS := HShift hL s z Y D hs₁ hz₁
    (fun i hi ↦ (hStep' i hi).trans_le (min_le_left _ _)) ρ hρ
    (hρ₀'.trans (min_le_left _ _)) hzρ
  have hG (i : J[l]) (hi : i∈g) : i∉a := (Finset.mem_sdiff.mp hi).2
  refine ⟨fun i hi ↦ (HS i (hG i hi)).1,?_⟩
  have hξ (i : J[l]) (hi : i∈g) : ‖ξ i-q • (1:M[k])‖≤r/2 :=
    (HS i (hG i hi)).2.1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hGrid (i : J[l]) (hi : i∈D₀) :
      (∑ t : Node[k],‖crossoverRadialContourGridWeight w n (ξ i) t‖)≤C₀*Real.exp (-σ*w) := by
    apply HGrid n ((le_max_right _ _).trans hW) q (sq_nonneg _) hs
    open scoped Matrix.Norms.Elementwise in
      apply (Matrix.norm_le_iff hb.le).mpr
    intro u v
    exact (norm_entry_le_ginibreL2OperatorNorm (ξ i-q • (1:M[k])) u v).trans
      ((HS i (hG i (hD₀ hi))).2.1.trans ((div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_eq (by ring)))
  have hMix (t : D₀→Node[k]) := HMixed hL ((le_max_left _ _).trans hW) hAspect g D₀ ξ t
    z Y q e c v (sq_nonneg _) (hs.trans hqMax₁.le) he hz heq hc.le hc₁ hcβ hv hξ
  let M := M₀*(N₁*(ENNReal.ofReal (C₁*Real.exp L)*∑ E : Finset J[l],P E))
  have hInt (t : D₀→Node[k]) :
      (∫⁻ R : J[l]→M[k], (∏ i∈Finset.univ \ g,ENNReal.ofReal (‖ginibreRingOrdinaryRedistributedFactor
          z R Y i‖^n)) * ‖f (crossoverBulkMixedRadialReadout g D₀ ξ t R)‖ₑ
          ∂Measure.pi (crossoverBulkMixedRadialLaw w n g))≤M := by
    refine (lintegral_mono (fun R ↦ mul_le_mul' le_rfl (hM _))).trans ?_
    unfold M
    simp_rw [show ∀ u v : ℝ≥0∞, u*(M₀*v)=M₀*(u*v) by intros; ac_rfl]
    rw [lintegral_const_mul' _ _ hM₀]
    apply mul_le_mul' le_rfl
    convert hMix t using 1
    simp [N₁,L,η,P,θ,a,w,g,mul_assoc]
  have h := enorm_crossoverBulkMixedContourSector_le w n z Y g D₀ f M hInt
    (show 0≤C₀*Real.exp (-σ*w) by positivity) hGrid
  change _≤Q*(θ₀^D₀.card*M) at h
  refine h.trans ?_
  have hNorm : Q*N₁ = N₀*ENNReal.ofReal ((∏ i∈g,crossoverBulkCenteredRadialAngularSiteWeight n z s Y i) *
      Real.exp (w*(k+1:ℝ)*(e^2-q)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i)) := by
    have hA : Finset.univ \ g=a := by ext i; simp [g]
    have h := crossoverBulkPolarSectorNormalization n z s Y g e c
    dsimp only at h
    rw [hA] at h
    exact h
  have hAngle := HPref hL n s d Y D hs₁ hd hTrace
    (fun i hi ↦ (hStep' i hi).trans_le (min_le_right _ _)) ε e c hε he he₁ he' hε₁ hε₂
  have hL' : L≤(A+2*B)*G₁*(G+(l+1:ℝ)*ρ) := by
    have hGap i : 0≤ginibreRingAngularGap Y i := (ginibreRingAngularGap_range Y i).1
    have hS (u : J[l]→ℝ) (hU : ∀ i∈g,u i≤G₁*(ginibreRingAngularGap Y i+ρ)) :
        (∑ i∈g,u i)≤G₁*(G+(l+1:ℝ)*ρ) := by
      have h := Finset.sum_le_sum hU
      rw [← Finset.mul_sum] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hG₁.le)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g)
        (fun i _ _ ↦ add_nonneg (hGap i) hρ)).trans_eq ?_
      simp [G,Finset.sum_add_distrib,nsmul_eq_mul,Fintype.card_fin,Nat.cast_succ]
    have hTr (i : J[l]) (hi : i∈g) : |(η i).trace.re|≤G₁*(ginibreRingAngularGap Y i+ρ) := by
      rw [show η i=-(ξ i-q • (1:M[k])) by unfold η; abel,Matrix.trace_neg,Complex.neg_re,abs_neg]
      exact (HS i (hG i hi)).2.2.2
    have hEn (i : J[l]) (hi : i∈g) : ‖η i‖^2≤G₁*(ginibreRingAngularGap Y i+ρ) := by
      unfold η
      rw [norm_sub_rev]
      refine ((HS i (hG i hi)).2.2.1).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) hG₁.le)
      rw [pow_two]
      exact mul_le_of_le_one_right hρ hρ₁
    have h₁ := mul_le_mul_of_nonneg_left (hS _ hTr) hA
    have h₂ := mul_le_mul_of_nonneg_left (hS _ hEn) (show 0≤2*B by positivity)
    unfold L
    nlinarith only [h₁,h₂]
  let J₀ := crossoverBulkOrdinaryIntactAngularWeight a n q c Y
  have hJ : 0≤J₀ := by
    unfold J₀ crossoverBulkOrdinaryIntactAngularWeight
    refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ?_) (Real.exp_nonneg _)
    unfold crossoverBulkOrdinaryAngularSiteWeight
    positivity
  let u := (∏ i∈g,crossoverBulkCenteredRadialAngularSiteWeight n z s Y i) *
      Real.exp (w*(k+1:ℝ)*(e^2-q)*(a.card:ℝ)-c*(n:ℝ)*∑ i∈a,ginibreRingAngularGap Y i)
  have hU : 0≤u := by
    unfold u
    refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ?_) (Real.exp_nonneg _)
    unfold crossoverBulkCenteredRadialAngularSiteWeight
    positivity
  have hMain : u*(C₁*Real.exp L) ≤
      J₀*Real.exp (C*(1+(D.card:ℝ))+C*G+C*((l+1:ℝ)*ρ))*C := by
    have hG : 0≤G := Finset.sum_nonneg fun i _ ↦ (ginibreRingAngularGap_range Y i).1
    have hD : 0≤(D.card:ℝ) := Nat.cast_nonneg _
    have hρ' : 0≤(l+1:ℝ)*ρ := by positivity
    have hBC : 0≤(A+2*B)*G₁ := by positivity
    have hExp : G₂*(1+(D.card:ℝ))+G₂*G+L≤C*(1+(D.card:ℝ))+C*G+C*((l+1:ℝ)*ρ) := by
      have hCG : G₂+(A+2*B)*G₁≤C := by unfold C; linarith only [hC₁]
      have hCD : G₂≤C := by linarith only [hCG,hBC]
      have hCρ : (A+2*B)*G₁≤C := by linarith only [hCG,hG₂]
      nlinarith only [hL',mul_le_mul_of_nonneg_right hCG hG,
        mul_le_mul_of_nonneg_right hCD (show 0≤1+(D.card:ℝ) by positivity),
        mul_le_mul_of_nonneg_right hCρ hρ']
    have hC' : C₁≤C := by unfold C; linarith only [hG₂,hBC]
    calc
      _ ≤ (J₀*Real.exp (G₂*(1+(D.card:ℝ))+G₂*G))*(C₁*Real.exp L) :=
        mul_le_mul_of_nonneg_right hAngle (by positivity)
      _ = J₀*Real.exp (G₂*(1+(D.card:ℝ))+G₂*G+L)*C₁ := by rw [Real.exp_add (G₂*(1+(D.card:ℝ))+G₂*G) L]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hJ)
        hC' hC₁.le (by positivity)
  unfold M
  change Q*(θ₀^D₀.card*(M₀*(N₁*(ENNReal.ofReal (C₁*Real.exp L)*∑ E : Finset J[l],P E)))) ≤
    N₀*ENNReal.ofReal (J₀*Real.exp (C*(1+(D.card:ℝ))+C*G+C*((l+1:ℝ)*ρ))) *
      (M₀*ENNReal.ofReal C*θ₀^D₀.card*∑ E : Finset J[l],P E)
  calc
    _ = (Q*N₁)*(ENNReal.ofReal (C₁*Real.exp L)* (M₀*θ₀^D₀.card*∑ E : Finset J[l],P E)) := by ac_rfl
    _ = N₀*(ENNReal.ofReal (u*(C₁*Real.exp L))*(M₀*θ₀^D₀.card*∑ E : Finset J[l],P E)) := by
      rw [hNorm,ENNReal.ofReal_mul hU]
      unfold u
      ac_rfl
    _ ≤ _ := by
      have hh := ENNReal.ofReal_le_ofReal hMain
      rw [ENNReal.ofReal_mul (by positivity : 0≤J₀*Real.exp (C*(1+(D.card:ℝ))+C*G+C*((l+1:ℝ)*ρ)))] at hh
      exact (mul_le_mul' le_rfl (mul_le_mul' hh le_rfl)).trans_eq (by ac_rfl)

end NHBandPoisson
