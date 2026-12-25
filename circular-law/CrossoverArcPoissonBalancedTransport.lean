module

public import CrossoverArcPoissonTransport
public import NHBandPoisson.CrossoverArcLatticePartition
public import NHBandPoisson.CrossoverPoissonArcBalance

/-! Choosing the arc count in the Poisson endpoint proof gives the
stated vanishing rate for the independently shifted arc comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson

theorem eventually_exists_crossoverArcPoissonBalancedTransport
    {I : Type*} [Fintype I] {T : ℝ} (hT : 3≤T)
    (l k : ℕ→ℕ) (hl : Tendsto l atTop atTop) (hk : Tendsto k atTop atTop)
    (hLen : ∀ n,3≤l n+1) (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/(k n+1)) atTop (𝓝 (2*T/3)))
    {D : I → Set ℂ} (hD : ∀ i,IsCompact (D i)) (hDis : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (hVol : 0 < volume.real (⋃ i,D i)) {δ : ℝ} (hδ : 0 < δ)
    (hDiam : ∀ u∈⋃ i,D i,∀ v∈⋃ i,D i,‖v-u‖≤δ) {α : ℝ} (hα : 0 < α) :
    let q := ⌈1/((Real.log T/T^2)^(1/3:ℝ))⌉₊
    let hq : 0 < q := (crossoverPoissonArcBalance hT (le_refl (0:ℝ))).1
    let d := crossoverArcReciprocalLength hq
    let v := volume.real (⋃ i,D i)
    let C := v^2/Real.pi^2*(2+458/9)+4*v*δ^2/(Real.pi*Real.log 2)+v/Real.pi*Real.sqrt 229
    ∀ᶠ n in atTop, ∃ hqL : q≤l n+1,
      let A j := crossoverArcRotateSet (crossoverArcLatticeStart hq hqL j) (crossoverArcDiscreteInterval (l n) d)
      let ε : ℂ := crossoverArcIntervalMicroscopicScale (l n) (k n)
      let ν i := (volume (D i)/ENNReal.ofReal Real.pi).toNNReal
      ∃ Γ : Measure ((I → ℕ) × (I → ℕ)),
        Γ.map Prod.fst=crossoverArcShiftedCountLaw (W:=1+k n) A (fun _ ↦ 0) ε (T^10) D ∧
        Γ.map Prod.snd=poissonCountVectorLaw ν ∧
        (∫⁻ p,crossoverCountTransportCost p ∂Γ)≤
          ENNReal.ofReal (3*C*crossoverPoissonEndpointRate T+α) := by
  intro q hq d v C
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<(d:ℝ) := inv_pos.mpr hqr
  have hT₀ : 0 < T := by linarith
  have hT₁ : 0≤T⁻¹ := inv_nonneg.mpr hT₀.le
  have hJ : (Fintype.card (Fin q):ℝ)*d=1 := by
    rw [Fintype.card_fin]
    exact mul_inv_cancel₀ hqr.ne'
  have hJ' : (q:ℝ)*d=1 := by simpa only [Fintype.card_fin] using hJ
  have hCount : (d:ℝ)⁻¹≤2*T := by
    change ((q:ℝ)⁻¹)⁻¹≤2*T
    rw [inv_inv]
    exact crossoverPoissonArcChoice_card_le hT
  have hLarge : ∀ᶠ n in atTop,q≤l n+1 :=
    (eventually_ge_atTop q).filter_mono (tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl)
  let s (n : ℕ) (j : Fin q) : Fin (l n+1) :=
    if hqL : q≤l n+1 then crossoverArcLatticeStart hq hqL j else 0
  let η := α*(d:ℝ)/2
  have hη : 0 < η := by unfold η; positivity
  have hη' : 2*(q:ℝ)*η=α := by
    unfold η
    calc
      _ = α*((q:ℝ)*(d:ℝ)) := by ring
      _ = _ := by rw [hJ',mul_one]
  have hBalance : (d:ℝ)+T*d^2+T⁻¹≤3*crossoverPoissonEndpointRate T := by
    have h := (crossoverPoissonArcBalance hT (le_refl (0:ℝ))).2
    simpa only [d,q,crossoverArcReciprocalLength,one_div,zero_mul,zero_div,mul_zero,zero_add] using h
  have hCoupling := eventually_exists_crossoverArcPoissonTransport hT l k hl hk hLen hRatio
    d hd hCount hJ s hD hDis hVol hδ hDiam hη
  filter_upwards [hLarge,hCoupling] with n hn hΓ
  obtain ⟨Γ,hΓ₁,hΓ₂,hCost⟩ := hΓ
  refine ⟨hn,Γ,?_,hΓ₂,hCost.trans ?_⟩
  · simpa only [s,dite_eq_left hn] using hΓ₁
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv : 0 < v := hVol
  let A₀ := v^2/Real.pi^2*(2+458*(T⁻¹)^2)
  let A₁ := 2*v*δ^2/(Real.pi*Real.log 2)
  let A₂ := v/Real.pi*Real.sqrt 229
  let B₀ := v^2/Real.pi^2*(2+458/9)
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have hA₁ : 0≤A₁ := by unfold A₁; positivity
  have hA₂ : 0≤A₂ := by unfold A₂; positivity
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  have hInv : T⁻¹≤(3:ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have hA₀B₀ : A₀≤B₀ := by
    dsimp only [A₀,B₀]
    gcongr
    calc
      458*(T⁻¹)^2 ≤ 458*((3:ℝ)⁻¹)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₁ hInv 2) (by norm_num)
      _ = 458/9 := by norm_num
  have hM₀ : v^2*(d:ℝ)/Real.pi^2*(2+458*(T⁻¹)^2)=A₀*d := by unfold A₀; ring
  have hM₂ : v/Real.pi*Real.sqrt 229*T⁻¹=A₂*T⁻¹ := rfl
  have hC : C=B₀+2*A₁+A₂ := by dsimp only [C,B₀,A₁,A₂]; ring
  have hQ : (2:ℝ≥0∞)*(Fintype.card (Fin q):ℝ≥0∞)=ENNReal.ofReal (2*(q:ℝ)) := by
    rw [Fintype.card_fin,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_natCast]
    norm_num
  change ENNReal.ofReal (v^2*(d:ℝ)/Real.pi^2*(2+458*(T⁻¹)^2))+
    2*(Fintype.card (Fin q):ℝ≥0∞)*ENNReal.ofReal (A₁*d*(d+T*d^2/6)+η)+
    ENNReal.ofReal (A₂*T⁻¹)≤_
  rw [hM₀,hQ,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hA₀ hd.le) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hA₂ hT₁)]
  apply ENNReal.ofReal_le_ofReal
  have hDiscard : 2*(q:ℝ)*(A₁*d*(d+T*d^2/6)+η)=2*A₁*(d+T*d^2/6)+α := by
    calc
      _ = 2*A₁*((q:ℝ)*(d:ℝ))*(d+T*d^2/6)+2*(q:ℝ)*η := by ring
      _ = _ := by rw [hJ',hη',mul_one]
  rw [hDiscard]
  have hExtra : (d:ℝ)+T*d^2/6≤(d:ℝ)+T*d^2+T⁻¹ := by
    linarith only [hT₁,show 0≤T*(d:ℝ)^2 by positivity]
  have hD₀ : (d:ℝ)≤(d:ℝ)+T*d^2+T⁻¹ :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hT₁)
  have hD₂ : T⁻¹≤(d:ℝ)+T*d^2+T⁻¹ := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ B₀*(d:ℝ)+(2*A₁*(d+T*d^2/6)+α)+A₂*T⁻¹ := by gcongr
    _ ≤ C*((d:ℝ)+T*d^2+T⁻¹)+α := by
      rw [hC,add_mul,add_mul]
      linarith only [mul_le_mul_of_nonneg_left hD₀ hB₀,
        mul_le_mul_of_nonneg_left hExtra (show 0≤2*A₁ by positivity),
        mul_le_mul_of_nonneg_left hD₂ hA₂]
    _ ≤ _ := by
      rw [mul_comm (3:ℝ) C,mul_assoc]
      have hC₀ : 0≤C := by rw [hC]; positivity
      exact add_le_add_left (mul_le_mul_of_nonneg_left hBalance hC₀) α

end NHBandPoisson
