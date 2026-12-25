module

public import NHBandPoisson.UnitDyadicGrid
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Compact

/-! A uniform geometric bound on adjacent dyadic increments and
a fixed start give a compact set of continuous paths. -/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology BoundedContinuousFunction

namespace NHBandPoisson

def unitDyadicPathSet (q C : ℝ) : Set C(unitInterval, ℝ) :=
  {f | f 0 = 0 ∧ ∀ m : ℕ, ∀ i : Fin (2^m),
    dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ)) ≤ C*q^m}

theorem isClosed_unitDyadicPathSet (q C : ℝ) : IsClosed (unitDyadicPathSet q C) := by
  have h₀ : IsClosed {f : C(unitInterval, ℝ) | f 0 = 0} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  have h₁ : IsClosed {f : C(unitInterval, ℝ) | ∀ m : ℕ, ∀ i : Fin (2^m),
      dist (f (unitDyadicGrid m i.castSucc)) (f (unitDyadicGrid m i.succ)) ≤ C*q^m} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun i ↦ isClosed_le
      ((continuous_eval_const _).dist (continuous_eval_const _)) continuous_const
  exact h₀.inter h₁

private theorem dist_dyadicLower_succ_le {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    {f : C(unitInterval, ℝ)} (hf : f ∈ unitDyadicPathSet q C) (m : ℕ) (t : unitInterval) :
    dist (f (unitDyadicLower m t)) (f (unitDyadicLower (m+1) t)) ≤ C*q^(m+1) := by
  let j := (unitDyadicIndex m t).val
  have hMove {i : Fin (2^(m+1)+1)} (hi : i.val = 2*j) :
      unitDyadicGrid (m+1) i = unitDyadicLower m t := by
    apply Subtype.ext
    simp only [unitDyadicGrid_val,hi,unitDyadicLower,j,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    field_simp
  rcases unitDyadicIndex_succ_val m t with hEven | hOdd
  · have he := hMove hEven
    change unitDyadicLower (m+1) t = unitDyadicLower m t at he
    rw [he,dist_self]
    positivity
  · have hi : 2*j < 2^(m+1) := by
      have h := (unitDyadicIndex (m+1) t).isLt
      change (unitDyadicIndex (m+1) t).val = 2*j+1 at hOdd
      rw [hOdd] at h
      omega
    let i : Fin (2^(m+1)) := ⟨2*j,hi⟩
    have he : i.succ = unitDyadicIndex (m+1) t := Fin.ext hOdd.symm
    have h := hf.2 (m+1) i
    rw [hMove (i:=i.castSucc) rfl,he] at h
    exact h

private theorem dist_dyadicLower_pair_le {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    {f : C(unitInterval, ℝ)} (hf : f ∈ unitDyadicPathSet q C) (m : ℕ) {s t : unitInterval}
    (hst : s ≤ t) (hd : dist t s ≤ ((2:ℝ)^m)⁻¹) :
    dist (f (unitDyadicLower m s)) (f (unitDyadicLower m t)) ≤ C*q^m := by
  let i := (unitDyadicIndex m s).val
  let j := (unitDyadicIndex m t).val
  have h₀ : i ≤ j := monotone_unitDyadicIndex m hst
  have h₁ : j ≤ i+1 := unitDyadicIndex_le_add_one hst hd
  have h : j = i ∨ j = i+1 := by omega
  rcases h with he | he
  · have he' : unitDyadicIndex m t = unitDyadicIndex m s := Fin.ext he
    simp only [unitDyadicLower,he',dist_self]
    positivity
  · have hi : i < 2^m := by
      have hj := (unitDyadicIndex m t).isLt
      change j < 2^m+1 at hj
      omega
    let k : Fin (2^m) := ⟨i,hi⟩
    have hk₀ : k.castSucc = unitDyadicIndex m s := Fin.ext rfl
    have hk₁ : k.succ = unitDyadicIndex m t := Fin.ext he.symm
    simpa only [hk₀,hk₁,unitDyadicLower] using hf.2 m k

theorem dist_le_of_mem_unitDyadicPathSet {q C : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C)
    {f : C(unitInterval, ℝ)} (hf : f ∈ unitDyadicPathSet q C) (m : ℕ) {s t : unitInterval}
    (hd : dist s t ≤ ((2:ℝ)^m)⁻¹) :
    dist (f s) (f t) ≤ C*q^m*(1+2/(1-q)) := by
  have hTail (x : unitInterval) :
      dist (f (unitDyadicLower m x)) (f x) ≤ C*q^m/(1-q) := by
    have hT := f.continuous.continuousAt.tendsto.comp (tendsto_unitDyadicLower x)
    have hStep (j : ℕ) :
        dist (f (unitDyadicLower j x)) (f (unitDyadicLower (j+1) x)) ≤ C*q^j := by
      apply (dist_dyadicLower_succ_le hq hC hf j x).trans
      rw [pow_succ,← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hq₁.le
    exact dist_le_of_le_geometric_of_tendsto q C hq₁ hStep hT m
  have hMiddle : dist (f (unitDyadicLower m s)) (f (unitDyadicLower m t)) ≤ C*q^m := by
    rcases le_total s t with h | h
    · exact dist_dyadicLower_pair_le hq hC hf m h (by rwa [dist_comm])
    · rw [dist_comm]
      exact dist_dyadicLower_pair_le hq hC hf m h hd
  calc
    _ ≤ dist (f s) (f (unitDyadicLower m s)) +
        dist (f (unitDyadicLower m s)) (f (unitDyadicLower m t)) +
        dist (f (unitDyadicLower m t)) (f t) := dist_triangle4 _ _ _ _
    _ ≤ C*q^m/(1-q)+C*q^m+C*q^m/(1-q) := by
      rw [dist_comm (f s)]
      exact add_le_add (add_le_add (hTail s) hMiddle) (hTail t)
    _ = _ := by ring

theorem isCompact_unitDyadicPathSet {q C : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C) :
    IsCompact (unitDyadicPathSet q C) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact unitInterval ℝ
  let K := e.symm ⁻¹' unitDyadicPathSet q C
  let R := C*(1+2/(1-q))
  have hEq (g : unitInterval →ᵇ ℝ) (s : unitInterval) : e.symm g s = g s := rfl
  have hBound (g : unitInterval →ᵇ ℝ) (s : unitInterval) (hg : g ∈ K) :
      g s ∈ Icc (-R) R := by
    have hd : dist s (0:unitInterval) ≤ ((2:ℝ)^0)⁻¹ := by
      change |(s:ℝ)-0| ≤ _
      rw [sub_zero,abs_of_nonneg s.2.1,pow_zero,inv_one]
      exact s.2.2
    have h := dist_le_of_mem_unitDyadicPathSet hq hq₁ hC hg 0 hd
    have h0 : e.symm g 0 = 0 := hg.1
    rw [h0,hEq,Real.dist_eq,sub_zero,pow_zero,mul_one] at h
    exact abs_le.mp h
  have hEqui : UniformEquicontinuous (fun (g : K) (s : unitInterval) ↦ g.val s) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    have hSmall : Tendsto (fun m : ℕ ↦ C*q^m*(1+2/(1-q))) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).const_mul C).mul_const (1+2/(1-q))
    obtain ⟨m,hm⟩ := (hSmall.eventually (gt_mem_nhds hε)).exists
    refine ⟨((2:ℝ)^m)⁻¹,by positivity,fun s t hst g ↦ ?_⟩
    have h := dist_le_of_mem_unitDyadicPathSet hq hq₁ hC g.2 m hst.le
    rw [hEq,hEq] at h
    exact h.trans_lt hm
  have hK : IsClosed K := (isClosed_unitDyadicPathSet q C).preimage e.symm.continuous
  have h := BoundedContinuousFunction.arzela_ascoli₂ _ isCompact_Icc K hK
    hBound hEqui.equicontinuous
  have he : e.symm '' K = unitDyadicPathSet q C := image_preimage_eq _ e.symm.surjective
  rw [← he]
  exact h.image e.symm.continuous

end NHBandPoisson
