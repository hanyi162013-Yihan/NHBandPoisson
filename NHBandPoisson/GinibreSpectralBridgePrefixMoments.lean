module

public import NHBandPoisson.GinibreSpectralBridgeWindowMoments
public import NHBandPoisson.GinibreSpectralBridgeClosedSupport

/-! The energy moments of every nontrivial prefix of the heat bridge
have the total-time scale, using the shorter complementary arc. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" j "]" => ComplexUnitary (Fin j)

theorem ginibreCyclicWindowIndex_zero {m L : ℕ} [NeZero L] (hm : m≤L) (i : Fin m) :
    ginibreCyclicWindowIndex hm (0:Fin L) i=Fin.castLE hm i := by
  unfold ginibreCyclicWindowIndex
  rw [finCycle_apply,add_zero]

theorem ginibreOrderedFinProduct_cast {G : Type*} [Group G] {m n : ℕ} (he : m=n) (x : Fin n → G) :
    ginibreOrderedFinProduct (x ∘ Fin.cast he)=ginibreOrderedFinProduct x := by
  subst n
  rfl

private theorem ginibreOrderedFinProduct_split_window {G : Type*} [Group G] {l m : ℕ}
    (hm : m≤l) (x : Fin (l+1) → G) :
    let n := l+1-m
    let start : Fin (l+1) := ⟨m,by omega⟩
    let e := ginibreCyclicWindowIndex (show n≤l+1 by omega) start
    ginibreOrderedFinProduct (x ∘ Fin.castLE (show m≤l+1 by omega))*
      ginibreOrderedFinProduct (x ∘ e)=ginibreOrderedFinProduct x := by
  intro n start e
  have hsum : m+n=l+1 := by unfold n; omega
  rw [← ginibreOrderedFinProduct_append]
  have hL (i : Fin m) : Fin.cast hsum (Fin.castAdd n i)=Fin.castLE (show m≤l+1 by omega) i := Fin.ext rfl
  have hR (i : Fin n) : e i=Fin.cast hsum (Fin.natAdd m i) := by
    unfold e ginibreCyclicWindowIndex
    rw [finCycle_apply]
    apply Fin.ext
    rw [Fin.val_add]
    change (i.val+m)%(l+1)=m+i.val
    rw [Nat.add_comm i.val m]
    apply Nat.mod_eq_of_lt
    have hi := i.isLt
    change i.val<l+1-m at hi
    omega
  have hA : Fin.append (x ∘ Fin.castLE (show m≤l+1 by omega)) (x ∘ e)=x ∘ Fin.cast hsum := by
    have h₁ : (x ∘ Fin.castLE (show m≤l+1 by omega))=
        fun i : Fin m ↦ (x ∘ Fin.cast hsum) (Fin.castAdd n i) :=
      funext fun i ↦ congrArg x (hL i).symm
    have h₂ : (x ∘ e)=fun i : Fin n ↦ (x ∘ Fin.cast hsum) (Fin.natAdd m i) :=
      funext fun i ↦ congrArg x (hR i)
    rw [h₁,h₂,Fin.append_castAdd_natAdd]
  rw [hA,ginibreOrderedFinProduct_cast]

set_option maxHeartbeats 2600000 in
theorem exists_ginibreSpectralHeatBridge_prefix_energy_length_moments_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l m : ℕ, 0<m →
      ∀ hm : m≤l, (l+1:ℝ)*τ≤T →
      let v (x : Fin (l+1) → G[k]) :=
        ginibreOrderedFinProduct (x ∘ Fin.castLE (show m≤l+1 by omega))
      (∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy (v x))^j)
        ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((m:ℝ)*τ)^j) := by
  obtain ⟨T,hT,hWin⟩ := exists_ginibreSpectralHeatBridge_window_energy_moments_le k hk
  refine ⟨T,hT,fun j ↦ ?_⟩
  obtain ⟨C,hC,hM⟩ := hWin j
  refine ⟨C,hC,?_⟩
  intro τ hτ l m hm₀ hm hSmall v
  have hWin' (u : ℕ) (hu : 0<u) (huL : u≤l) (huS : l+1≤3*(l+1-u))
      (s : Fin (l+1)) (he : u≤l+1) :
      (∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy
          (ginibreOrderedFinProduct (x ∘ ginibreCyclicWindowIndex he s)))^j)
        ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((u:ℝ)*τ)^j) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le huL
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    subst l
    subst_vars
    have hRatio : ((u+1+n:ℕ)+1:ℝ)≤3*(n+1:ℝ) := by
      have hh : (u+1+n)+1≤3*(n+1) := by omega
      exact_mod_cast hh
    simpa only [Nat.cast_succ] using hM τ hτ u n hRatio hSmall s
  by_cases hmS : l+1≤3*(l+1-m)
  · have hh := hWin' m hm₀ hm hmS 0 (show m≤l+1 by omega)
    have he : ginibreCyclicWindowIndex (show m≤l+1 by omega) (0:Fin (l+1))=
        (Fin.castLE (show m≤l+1 by omega) : Fin m → Fin (l+1)) :=
      funext (ginibreCyclicWindowIndex_zero _)
    rw [he] at hh
    exact hh
  · let n := l+1-m
    have hn₀ : 0<n := by unfold n; omega
    have hnL : n≤l := by unfold n; omega
    have hnS : l+1≤3*(l+1-n) := by unfold n; omega
    let start : Fin (l+1) := ⟨m,by omega⟩
    let e := ginibreCyclicWindowIndex (show n≤l+1 by omega) start
    let w (x : Fin (l+1) → G[k]) := ginibreOrderedFinProduct (x ∘ e)
    have hEQ : ∀ᵐ x ∂ginibreSpectralHeatBridge k τ l,
        ginibreAngularStepEnergy (v x)=ginibreAngularStepEnergy (w x) := by
      filter_upwards [ae_ginibreSpectralHeatBridge_product_one k τ l] with x hx
      have he : v x*w x=1 := (ginibreOrderedFinProduct_split_window hm x).trans hx
      rw [show v x=(w x)⁻¹ from eq_inv_of_mul_eq_one_left he,ginibreAngularStepEnergy_inv]
    calc
      _ = ∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy (w x))^j)
          ∂ginibreSpectralHeatBridge k τ l := by
        apply lintegral_congr_ae
        filter_upwards [hEQ] with x hx
        rw [hx]
      _ ≤ ENNReal.ofReal (C*((n:ℝ)*τ)^j) := hWin' n hn₀ hnL hnS start (show n≤l+1 by omega)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hn : n≤m := by unfold n; omega
        gcongr


set_option maxHeartbeats 2600000 in
theorem exists_ginibreSpectralHeatBridge_prefix_energy_moments_le (k : ℕ) (hk : 0<k) :
    ∃ T : ℝ, 0<T ∧ ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ τ : ℝ, 0<τ → ∀ l m : ℕ, 0<m →
      ∀ hm : m≤l, (l+1:ℝ)*τ≤T →
      let v (x : Fin (l+1) → G[k]) :=
        ginibreOrderedFinProduct (x ∘ Fin.castLE (show m≤l+1 by omega))
      (∫⁻ x, ENNReal.ofReal ((ginibreAngularStepEnergy (v x))^j)
        ∂ginibreSpectralHeatBridge k τ l)≤ENNReal.ofReal (C*((l+1:ℝ)*τ)^j) := by
  obtain ⟨T,hT,h⟩ := exists_ginibreSpectralHeatBridge_prefix_energy_length_moments_le k hk
  refine ⟨T,hT,fun j ↦ ?_⟩
  obtain ⟨C,hC,he⟩ := h j
  refine ⟨C,hC,?_⟩
  intro τ hτ l m hm₀ hm hSmall v
  refine (he τ hτ l m hm₀ hm hSmall).trans (ENNReal.ofReal_le_ofReal ?_)
  have hCast : (m:ℝ)≤l+1 := by exact_mod_cast (show m≤l+1 by omega)
  gcongr

end NHBandPoisson
