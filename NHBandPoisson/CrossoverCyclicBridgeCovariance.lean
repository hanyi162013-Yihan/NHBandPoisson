module

public import NHBandPoisson.CrossoverBrownianDriverCovariance

/-! On the bridge, cyclic rotation and subtraction of the value at
the new origin preserves the covariance kernel. -/

@[expose] public noncomputable section

open Set

namespace NHBandPoisson

private def bridgeIncrementVariance (s t : ℝ) : ℝ := |s-t|-(s-t)^2

def crossoverBrownianCyclicWrap (r s : ℝ) : ℝ := if r+s<1 then r+s else r+s-1

private theorem bridgeIncrementVariance_wrap (r : ℝ) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    bridgeIncrementVariance (crossoverBrownianCyclicWrap r s) (crossoverBrownianCyclicWrap r t)=
      bridgeIncrementVariance s t := by
  unfold crossoverBrownianCyclicWrap bridgeIncrementVariance
  split_ifs with h₁ h₂ h₂
  · rw [show r+s-(r+t)=s-t by ring]
  · have h₀ : s≤t := by linarith
    have h₃ : 0≤r+s-(r+t-1) := by linarith only [hs.1,ht.2]
    rw [abs_of_nonpos (sub_nonpos.mpr h₀),abs_of_nonneg h₃]
    ring
  · have h₀ : t≤s := by linarith
    have h₃ : r+s-1-(r+t)≤0 := by linarith only [ht.1,hs.2]
    rw [abs_of_nonneg (sub_nonneg.mpr h₀),abs_of_nonpos h₃]
    ring
  · rw [show r+s-1-(r+t-1)=s-t by ring]

private theorem two_bridgeKernel_eq_variogram (s t : ℝ) :
    2*unitIntervalBridgeCovarianceKernel s t =
      (s-s^2)+(t-t^2)-bridgeIncrementVariance s t := by
  unfold unitIntervalBridgeCovarianceKernel bridgeIncrementVariance
  rcases le_total s t with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem unitIntervalBridgeCovarianceKernel_reanchored (r s t : ℝ)
    (hr : r<1) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    let u := crossoverBrownianCyclicWrap r s
    let v := crossoverBrownianCyclicWrap r t
    unitIntervalBridgeCovarianceKernel u v-unitIntervalBridgeCovarianceKernel u r-
      unitIntervalBridgeCovarianceKernel r v+unitIntervalBridgeCovarianceKernel r r =
        unitIntervalBridgeCovarianceKernel s t := by
  intro u v
  have hr₀ : crossoverBrownianCyclicWrap r 0=r := by simp [crossoverBrownianCyclicWrap,hr]
  have hUV : bridgeIncrementVariance u v=bridgeIncrementVariance s t :=
    bridgeIncrementVariance_wrap r hs ht
  have hUR : bridgeIncrementVariance u r=s-s^2 := by
    rw [← hr₀,show u=crossoverBrownianCyclicWrap r s from rfl,bridgeIncrementVariance_wrap r hs (by simp)]
    simp [bridgeIncrementVariance,abs_of_nonneg hs.1]
  have hRV : bridgeIncrementVariance r v=t-t^2 := by
    rw [← hr₀,show v=crossoverBrownianCyclicWrap r t from rfl,bridgeIncrementVariance_wrap r (by simp) ht]
    simp [bridgeIncrementVariance,abs_of_nonneg ht.1]
  have hRR : bridgeIncrementVariance r r=0 := by simp [bridgeIncrementVariance]
  linarith only [two_bridgeKernel_eq_variogram u v,two_bridgeKernel_eq_variogram u r,
    two_bridgeKernel_eq_variogram r v,two_bridgeKernel_eq_variogram r r,
    two_bridgeKernel_eq_variogram s t,hUV,hUR,hRV,hRR]

theorem crossoverBridgeGrid_kernel_reanchored (m : ℕ) (r i j : Fin (m+1)) :
    let g (k : Fin (m+1)) := crossoverGridEndpoint m k.castSucc
    unitIntervalBridgeCovarianceKernel (g (r+i)) (g (r+j))-
      unitIntervalBridgeCovarianceKernel (g (r+i)) (g r)-
      unitIntervalBridgeCovarianceKernel (g r) (g (r+j))+
      unitIntervalBridgeCovarianceKernel (g r) (g r)=
        unitIntervalBridgeCovarianceKernel (g i) (g j) := by
  intro g
  let d := (m+1:ℝ)
  have hd : 0<d := by unfold d; positivity
  have hval (k : Fin (m+1)) : (g k:ℝ)=(k.val:ℝ)/d := rfl
  have hR (k : Fin (m+1)) : (g k:ℝ)<1 := by
    rw [hval,div_lt_one hd]
    unfold d
    exact_mod_cast k.isLt
  have hAdd (k : Fin (m+1)) : (g (r+k):ℝ)=crossoverBrownianCyclicWrap (g r) (g k) := by
    have hLt : (g r:ℝ)+(g k:ℝ)<1 ↔ r.val+k.val<m+1 := by
      rw [hval,hval,← add_div,div_lt_one hd]
      unfold d
      exact_mod_cast Iff.rfl
    unfold crossoverBrownianCyclicWrap
    simp only [hLt]
    rw [hval,Fin.val_add,hval,hval]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h,Nat.cast_add,add_div]
    · have h' : m+1≤r.val+k.val := Nat.le_of_not_gt h
      have h'' : r.val+k.val-(m+1)<m+1 := by omega
      rw [Nat.mod_eq_sub_mod h',Nat.mod_eq_of_lt h'',Nat.cast_sub h',Nat.cast_add,Nat.cast_succ]
      change ((r.val:ℝ)+k.val-d)/d=(r.val:ℝ)/d+k.val/d-1
      field_simp [hd.ne']
  have h := unitIntervalBridgeCovarianceKernel_reanchored (g r) (g i) (g j) (hR r) (g i).2 (g j).2
  simpa only [← hAdd i,← hAdd j] using h

end NHBandPoisson
