module

public import CrossoverArcMarkedPalmCalibration
public import NHBandPoisson.CrossoverArcMarkedBorderProduct
public import NHBandPoisson.CrossoverArcPalmSeparation

/-! The finite mixed spatial cofactor estimate, uniform over bounded
microscopic pin profiles, for separated continuum marks. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "A" => AddCircle (1:ℝ)
local notation "H" => (AddCircle.haarAddCircle : Measure A)

def crossoverArcCenterMarkedBorderProduct {l : ℕ} (k : ℕ) (g b : ℝ→ℂ)
    (a : Fin (l+1)→ℂ) : ℝ≥0∞ :=
  let m := l+(l+1)*k
  let h : (l+1)*(1+k)=m+1 := by dsimp only [m]; ring
  let ε : ℂ := (crossoverArcIntervalMicroscopicScale l k : ℂ)
  crossoverArcSpatialMarkedBorderProduct h (Nat.add_comm 1 m) ε
    (fun i ↦ ε*a i) (fun i ↦ g (quadraticRingSiteTime i)) (fun i ↦ b (quadraticRingSiteTime i))

set_option maxHeartbeats 9000000 in
theorem eventually_crossoverArcCenterMarkedBorderProduct_le_location_of_discrepancy
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
    (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
    (gₙ bₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1) (hbₙ : ∀ n t,‖bₙ n t‖≤1)
    (hDg : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
    (hDb : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (bₙ n) b) atTop (𝓝 0))
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) {B : ℝ} (hB : 0≤B) {C : ℝ≥0∞}
    (hC :
      let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      let Υ (g : ℝ→ℂ) (f : P) :=
        crossoverArcPalmLocationMoment T (fun x : A ↦ g (crossoverRankOneMarkTime x)) f
      ENNReal.ofReal Real.pi⁻¹*((Υ g f)^(1/2:ℝ)*(Υ b f)^(1/2:ℝ)+
        (Υ g (1-f))^(1/2:ℝ)*(Υ b (1-f))^(1/2:ℝ))<C) :
    ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ, (∀ i,‖a i‖≤B) →
      crossoverArcCenterMarkedBorderProduct (k n) (gₙ n) (bₙ n) a≤C := by
  let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  let Υ (g : ℝ→ℂ) (f : P) :=
    crossoverArcPalmLocationMoment T (fun x : A ↦ g (crossoverRankOneMarkTime x)) f
  let ψ (f : P) (p : P) := crossoverArcPalmLocationTest f (unitIntervalNormalizedExponentialPath 1 p)
  let Z (n : ℕ) (g : ℝ→ℂ) (f : P) (a : Fin (l n+1)→ℂ) :=
    crossoverArcCenterDensityMarkedPathTest (k n) g a (ψ f)
  let c := ENNReal.ofReal Real.pi⁻¹
  change c*((Υ g f)^(1/2:ℝ)*(Υ b f)^(1/2:ℝ)+
    (Υ g (1-f))^(1/2:ℝ)*(Υ b (1-f))^(1/2:ℝ))<C at hC
  have hF₀ (t : unitInterval) : 0≤(1-f) t := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_nonneg]
    exact hf₁ t
  have hF₁ (t : unitInterval) : (1-f) t≤1 := by
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,sub_le_self_iff]
    exact hf t
  have hT : 0 < T := by exact_mod_cast (show (0:ℝ)<3*τ/2 by positivity)
  have hΥ (g : ℝ→ℂ) (hg₁ : ∀ t,‖g t‖≤1) (f : P) (hf₁ : ∀ t,f t≤1) :
      c*Υ g f≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((crossoverArcPalmLocationMoment_le_one hT (fun x ↦ hg₁ (crossoverRankOneMarkTime x)) hf₁).trans_lt
      ENNReal.one_lt_top).ne
  have hRoot (x y : ℝ≥0∞) :
      (c*x)^(1/2:ℝ)*(c*y)^(1/2:ℝ)=c*(x^(1/2:ℝ)*y^(1/2:ℝ)) := by
    rw [ENNReal.mul_rpow_of_nonneg c x (by norm_num),ENNReal.mul_rpow_of_nonneg c y (by norm_num)]
    rw [show (c^(1/2:ℝ)*x^(1/2:ℝ))*(c^(1/2:ℝ)*y^(1/2:ℝ))=
      (c^(1/2:ℝ)*c^(1/2:ℝ))*(x^(1/2:ℝ)*y^(1/2:ℝ)) by ac_rfl]
    rw [← sq,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,
      ENNReal.rpow_one]
  classical
  let bad (n : ℕ) (a : Fin (l n+1)→ℂ) :=
    (∀ i,‖a i‖≤B) ∧ C<crossoverArcCenterMarkedBorderProduct (k n) (gₙ n) (bₙ n) a
  let a (n : ℕ) : Fin (l n+1)→ℂ := if h : ∃ v,bad n v then h.choose else 0
  have ha (n : ℕ) (i : Fin (l n+1)) : ‖a n i‖≤B := by
    unfold a
    split
    next h => exact h.choose_spec.1 i
    next => simpa using hB
  have hMass (g : ℝ→ℂ) (hg : Measurable g) (hg₁ : ∀ t,‖g t‖≤1)
      (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
      (G : ℕ→ℝ→ℂ) (hG : ∀ n t,‖G n t‖≤1)
      (hDisc : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (G n) g) atTop (𝓝 0))
      (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
      Tendsto (fun n ↦ (Z n (G n) f (a n))^(1/2:ℝ)) atTop (𝓝 ((c*Υ g f)^(1/2:ℝ))) :=
    (ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto.comp
      (tendsto_crossoverArcCenterDensityMarkedPalmLocation_of_discrepancy hτ l k hl hk hLen hRatio
        g hg hg₁ hgc G hG hDisc a hB ha f hf hf₁)
  have hProd (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) :
      Tendsto (fun n ↦ (Z n (gₙ n) f (a n))^(1/2:ℝ)*(Z n (bₙ n) f (a n))^(1/2:ℝ)) atTop
        (𝓝 (c*((Υ g f)^(1/2:ℝ)*(Υ b f)^(1/2:ℝ)))) := by
    rw [← hRoot]
    exact ENNReal.Tendsto.mul (hMass g hg hg₁ hgc gₙ hgₙ hDg f hf hf₁)
      (Or.inr ((ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hΥ b hb₁ f hf₁)).ne))
      (hMass b hb hb₁ hbc bₙ hbₙ hDb f hf hf₁)
      (Or.inr ((ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hΥ g hg₁ f hf₁)).ne))
  have hBoth := (hProd f hf hf₁).add (hProd (1-f) hF₀ hF₁)
  rw [← mul_add] at hBoth
  filter_upwards [hBoth.eventually_lt_const hC] with n hn v hv
  by_contra! hfail
  have hex : ∃ v,bad n v := ⟨v,hv,hfail⟩
  have haBad : bad n (a n) := by simpa only [a,dite_eq_left hex] using hex.choose_spec
  let m := l n+(l n+1)*k n
  let hh : (l n+1)*(1+k n)=m+1 := by unfold m; ring
  let ε : ℂ := (crossoverArcIntervalMicroscopicScale (l n) (k n):ℂ)
  let β (i : Fin (l n+1)) := ε*a n i
  let G (i : Fin (l n+1)) := gₙ n (quadraticRingSiteTime i)
  let B' (i : Fin (l n+1)) := bₙ n (quadraticRingSiteTime i)
  have hBound := crossoverArcSpatialMarkedBorderProduct_le_location hh (Nat.add_comm 1 m)
    ε β G B' f hf hf₁
  change crossoverArcCenterMarkedBorderProduct (k n) (gₙ n) (bₙ n) (a n)≤
      (Z n (gₙ n) f (a n))^(1/2:ℝ)*(Z n (bₙ n) f (a n))^(1/2:ℝ)+
        (Z n (gₙ n) (1-f) (a n))^(1/2:ℝ)*(Z n (bₙ n) (1-f) (a n))^(1/2:ℝ) at hBound
  exact (not_le_of_gt (lt_trans hn haBad.2)) hBound

theorem eventually_crossoverArcCenterMarkedBorderProduct_le_location
    {τ : ℝ} (hτ : 0<τ) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
    (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
    (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
    (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
    (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
    (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
    (_hb₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),b (quadraticRingSiteTime i)≠0)
    (f : P) (hf : ∀ t,0≤f t) (hf₁ : ∀ t,f t≤1) {B : ℝ} (hB : 0≤B) {C : ℝ≥0∞}
    (hC :
      let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
      let Υ (g : ℝ→ℂ) (f : P) :=
        crossoverArcPalmLocationMoment T (fun x : A ↦ g (crossoverRankOneMarkTime x)) f
      ENNReal.ofReal Real.pi⁻¹*((Υ g f)^(1/2:ℝ)*(Υ b f)^(1/2:ℝ)+
        (Υ g (1-f))^(1/2:ℝ)*(Υ b (1-f))^(1/2:ℝ))<C) :
    ∀ᶠ n in atTop, ∀ a : Fin (l n+1)→ℂ, (∀ i,‖a i‖≤B) →
      crossoverArcCenterMarkedBorderProduct (k n) g b a≤C :=
  eventually_crossoverArcCenterMarkedBorderProduct_le_location_of_discrepancy hτ l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc
    (fun _ ↦ g) (fun _ ↦ b) (fun _ ↦ hg₁) (fun _ ↦ hb₁) (by simp) (by simp) f hf hf₁ hB hC

theorem exists_eventually_crossoverArcCenterMarkedBorderProduct_separated_le_of_discrepancy :
    ∃ c K : ℝ, 0<c ∧ 0≤K ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
      (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
      (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
      (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
      (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
      (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
      (gₙ bₙ : ℕ→ℝ→ℂ) (hgₙ : ∀ n t,‖gₙ n t‖≤1) (hbₙ : ∀ n t,‖bₙ n t‖≤1)
      (hDg : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (gₙ n) g) atTop (𝓝 0))
      (hDb : Tendsto (fun n ↦ crossoverArcMarkedMeshDiscrepancy (l n) (bₙ n) b) atTop (𝓝 0))
      {s t : Set A}, s.Nonempty → (∀ x : A, x∉s → g (crossoverRankOneMarkTime x)=0) →
        (∀ x : A, x∉t → b (crossoverRankOneMarkTime x)=0) → ∀ {r : ℝ}, 0 < r → r≤1 →
        (∀ x∈s,∀ y∈t,r≤dist x y) → ∀ {B : ℝ}, 0≤B → ∀ {e : ℝ}, 0 < e →
        ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
          crossoverArcCenterMarkedBorderProduct (k n) (gₙ n) (bₙ n) a≤
            ENNReal.ofReal (K*Real.exp (-c*(3*τ/2)*r)+e) := by
  obtain ⟨c,K,hc,hK,hSep⟩ := exists_crossoverArcPalmLocationMoment_product_le
  refine ⟨c,Real.pi⁻¹*K,hc,by positivity,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc gₙ bₙ hgₙ hbₙ hDg hDb s t hs hgs hbt r hr hr₁ hFar B hB e he
  let T : ℝ≥0 := ⟨3*τ/2,by positivity⟩
  obtain ⟨f,hf,hf₁,hBound⟩ := hSep (T:=T) hT hr hr₁ hs
    (fun x ↦ hg₁ (crossoverRankOneMarkTime x)) (fun x ↦ hb₁ (crossoverRankOneMarkTime x)) hgs hbt hFar
  apply eventually_crossoverArcCenterMarkedBorderProduct_le_location_of_discrepancy hτ l k hl hk hLen hRatio
    g b hg hb hg₁ hb₁ hgc hbc gₙ bₙ hgₙ hbₙ hDg hDb f hf hf₁ hB
  refine (mul_le_mul' le_rfl hBound).trans_lt ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),← mul_assoc]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ he)

theorem exists_eventually_crossoverArcCenterMarkedBorderProduct_separated_le :
    ∃ c K : ℝ, 0<c ∧ 0≤K ∧
      ∀ {τ : ℝ} (hτ : 0<τ) (hT : 2≤3*τ/2) (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
      (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 τ))
      (g b : ℝ→ℂ) (hg : Measurable g) (hb : Measurable b)
      (hg₁ : ∀ t,‖g t‖≤1) (hb₁ : ∀ t,‖b t‖≤1)
      (hgc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt g t)
      (hbc : ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioc 0 1),ContinuousAt b t)
      (_hg₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),g (quadraticRingSiteTime i)≠0)
      (_hb₀ : ∀ᶠ n in atTop,∃ i : Fin (l n+1),b (quadraticRingSiteTime i)≠0)
      {s t : Set A}, s.Nonempty → (∀ x : A, x∉s → g (crossoverRankOneMarkTime x)=0) →
        (∀ x : A, x∉t → b (crossoverRankOneMarkTime x)=0) → ∀ {r : ℝ}, 0 < r → r≤1 →
        (∀ x∈s,∀ y∈t,r≤dist x y) → ∀ {B : ℝ}, 0≤B → ∀ {e : ℝ}, 0 < e →
        ∀ᶠ n in atTop,∀ a : Fin (l n+1)→ℂ,(∀ i,‖a i‖≤B) →
          crossoverArcCenterMarkedBorderProduct (k n) g b a≤
            ENNReal.ofReal (K*Real.exp (-c*(3*τ/2)*r)+e) := by
  obtain ⟨c,K,hc,hK,hFamily⟩ := exists_eventually_crossoverArcCenterMarkedBorderProduct_separated_le_of_discrepancy
  refine ⟨c,K,hc,hK,?_⟩
  intro τ hτ hT l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc _ _
  exact hFamily hτ hT l k hl hk hLen hRatio g b hg hb hg₁ hb₁ hgc hbc
    (fun _ ↦ g) (fun _ ↦ b) (fun _ ↦ hg₁) (fun _ ↦ hb₁) (by simp) (by simp)


end NHBandPoisson
