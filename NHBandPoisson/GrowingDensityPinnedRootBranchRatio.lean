module

public import NHBandPoisson.GrowingDensityPinnedBranchRatioComparison
public import NHBandPoisson.GrowingDensityPinnedFrozenTransfer
public import NHBandPoisson.GrowingDensityFrozenPinRatio

/-! Express the actual distinguished-to-transverse root factor as a
quotient of two transverse-model entries, and then freeze both entries. -/

@[expose] public noncomputable section

open Set
open scoped Matrix

namespace NHBandPoisson

def growingDensityRootBranchTransferRatio (q a h x y : ℝ) (i j : Fin 2) : ℝ :=
  (h*(1-q)/a) * kernelInteriorTransfer 0 1 (1/3) (1/3) x y i j /
    kernelInteriorTransfer q a ((1-q)/3) ((1-q)/3) x y i j

theorem growingDensityFrozenPinDistinguishedRatio_eq_transfer_div {q : ℝ} (hq : 0≤q) (hq' : q<1)
    (i j : Fin 2) :
    growingDensityFrozenPinDistinguishedRatio q i j =
      kernelReferenceTransfer 0 i j/kernelReferenceTransfer q i j := by
  have ha : 0<1-q := sub_pos.mpr hq'
  have h : 0≤q/(1-q) := div_nonneg hq ha.le
  have h1 : 0<1+2*(q/(1-q)) := by linarith
  have h2 : 0<2+q/(1-q) := by linarith
  fin_cases i <;> fin_cases j <;>
    norm_num [growingDensityFrozenPinDistinguishedRatio,growingDensityFrozenPinReceivedEdges,
      growingDensityFrozenPinTransverseWeight,kernelReferenceTransfer] <;>
    field_simp [ha.ne',h1.ne',h2.ne'] <;> ring

theorem growingDensityPinnedFixedSignBranchRatio_eq_rootTransferRatio {W m : ℕ} (hW : 2≤W)
    (q : ℝ) (hq : 0≤q) (hq' : q<1) (y : Fin (m+1) → ℝ)
    (x : KernelFullTable (m+1)) (j : Fin m) (s : Fin (m+1) → Fin 2)
    (hA : 0<growingDensityPinnedTableCapacity W j.succ.castSucc x.1 j.succ.castSucc)
    (D : ℝ) (hD : 0≤D) (hy : ∀ e,|y e|≤D) :
    growingDensityPinnedFixedSignBranchRatio W j.succ.castSucc (kernelPathSignEquiv (m+1) s) q y x =
      growingDensityRootBranchTransferRatio q
        ((growingDensityPinnedTableCapacity W j.succ.castSucc x.1 j.succ.castSucc:ℝ)/W)
        (((W-1:ℕ):ℝ)/W) (y j.castSucc) (y j.succ) (s j.castSucc) (s j.succ) := by
  let r := j.succ.castSucc
  let A := growingDensityPinnedTableCapacity W r x.1
  let κ := kernelPathSignEquiv (m+1) s
  let l := y j.castSucc
  let v := y j.succ
  let E := kernelIncomingSlots (s j.castSucc) ∪ kernelOutgoingSlots (s j.succ)
  let b : ℝ := (1-q)/3
  let d := growingDensityPinnedFixedSignRowFactor W r false A q y κ r
  let t := growingDensityPinnedFixedSignRowFactor W r true A q y κ r
  let p := growingDensityPinnedReferenceBranchFactor W r true A
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  have hAm : (0:ℝ)<A r := Nat.cast_pos.mpr hA
  have hw₁ : (0:ℝ)<((W-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hb : 0<b := by unfold b; linarith
  have ht : 0<t := (by positivity : 0<Real.exp (-3*D)/3).trans_le
    (growingDensityPinnedFixedSignRowFactor_bounds W r true A q D hq hq'.le hD y hy κ r).1
  have hLocal (c : Bool) :
      growingDensityPinnedFixedSignRowFactor W r c A q y κ r =
      maskedReferenceLocalMinor Finset.univ l v (if c then 3*(W:ℝ)/(A r:ℝ) else 0) q E := by
    unfold r κ l v E growingDensityPinnedFixedSignRowFactor growingDensityPinnedReferenceBeta
    rw [kernelPathInterior_slots,openPathSlots_interior,
      show j.succ.castSucc=j.castSucc.succ from (Fin.succ_castSucc j).symm,openPathIncidentLog_succ,
      show j.castSucc.succ=j.succ.castSucc from Fin.succ_castSucc j,openPathIncidentLog_castSucc]
    cases c <;> simp
  have hDEntry : kernelInteriorTransfer 0 1 (1/3) (1/3) l v (s j.castSucc) (s j.succ)=(1/3)*d := by
    calc
      _ = kernelInteriorTransfer 0 (((1:ℕ):ℝ)/((1:ℕ):ℝ)) (1/3) (1/3) l v (s j.castSucc) (s j.succ) := by
        norm_num
      _ = _ := by
        rw [kernelInteriorTransfer_eq_local]
        unfold d
        rw [hLocal false]
        simp [E,maskedReferenceLocalMinor]
  have hTEntry : kernelInteriorTransfer q ((A r:ℝ)/W) b b l v (s j.castSucc) (s j.succ)=b*t := by
    rw [kernelInteriorTransfer_eq_local]
    change _ = b*growingDensityPinnedFixedSignRowFactor W r true A q y κ r
    rw [hLocal true]
    simp [E]
  change d/(p*t)=growingDensityRootBranchTransferRatio q ((A r:ℝ)/W)
    (((W-1:ℕ):ℝ)/W) l v (s j.castSucc) (s j.succ)
  unfold growingDensityRootBranchTransferRatio
  rw [hDEntry,show (1-q)/3=b from rfl,hTEntry]
  change d/(((A r:ℝ)/((W-1:ℕ):ℝ))*t)=_
  field_simp [hAm.ne',hw.ne',hw₁.ne',hb.ne',ht.ne']
  unfold b
  ring

private theorem abs_growingDensity_scaled_ratio_sub_le
    {n d n₀ d₀ c k e : ℝ} (hn₀ : 0<n₀) (hd₀ : 0<d₀) (hk : 0≤k)
    (he : 0≤e) (he₁ : e≤1/2)
    (hn : |n-n₀|≤e*n₀) (hd : |d-d₀|≤e*d₀) (hc : |c-1|≤k) :
    |c*n/d-n₀/d₀|≤(3*k+4*e)*(n₀/d₀) := by
  let u := n/n₀
  let v := d/d₀
  have hu : |u-1|≤e := by
    unfold u
    rw [← div_self hn₀.ne',← sub_div,abs_div,abs_of_pos hn₀]
    exact (div_le_iff₀ hn₀).mpr hn
  have hv : |v-1|≤e := by
    unfold v
    rw [← div_self hd₀.ne',← sub_div,abs_div,abs_of_pos hd₀]
    exact (div_le_iff₀ hd₀).mpr hd
  have hv₀ : 1/2≤v := by linarith only [(abs_le.mp hv).1,he₁]
  have hvp : 0<v := (by norm_num : (0:ℝ)<1/2).trans_le hv₀
  have hd' : 0<d := by
    have hh := (lt_div_iff₀ hd₀).mp hvp
    simpa only [zero_mul] using hh
  have hu' : |u|≤3/2 := by
    have h := abs_add_le (u-1) 1
    rw [sub_add_cancel,abs_one] at h
    linarith only [h,hu,he₁]
  have hNun : |c*u-v|≤(3/2)*k+2*e := by
    rw [show c*u-v=(c-1)*u+((u-1)-(v-1)) by ring]
    calc
      _ ≤ |(c-1)*u|+|(u-1)-(v-1)| := abs_add_le _ _
      _ ≤ k*(3/2)+(e+e) := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hc hu' (abs_nonneg _) hk) ((abs_sub _ _).trans (add_le_add hu hv))
      _ = _ := by ring
  have hh : |c*u-v|/v≤3*k+4*e := by
    refine (div_le_div₀ (by positivity) hNun (by norm_num : (0:ℝ)<1/2) hv₀).trans_eq ?_
    ring
  rw [show c*n/d-n₀/d₀=((c*u-v)/v)*(n₀/d₀) by
    unfold u v
    field_simp [hn₀.ne',hd₀.ne',hd'.ne'],abs_mul,abs_div,abs_of_pos hvp,abs_of_pos (div_pos hn₀ hd₀)]
  exact mul_le_mul_of_nonneg_right hh (div_nonneg hn₀.le hd₀.le)

theorem exists_growingDensity_rootBranchTransferRatio_relative {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1) :
    ∃ C≥0, ∃ K≥0, ∀ q∈Icc 0 Q, ∀ ε : ℝ, 0≤ε → ε≤(1-Q)/2 → C*ε≤1/2 →
      ∀ a h x y : ℝ, |a-(1-q)|≤ε → |h-1|≤ε → |x|≤ε → |y|≤ε →
      ∀ i j, |growingDensityRootBranchTransferRatio q a h x y i j -
        growingDensityFrozenPinDistinguishedRatio q i j|≤K*ε*growingDensityFrozenPinDistinguishedRatio q i j := by
  obtain ⟨C,hC,h⟩ := exists_growingDensityPinnedFrozenTransfer_relative hQ₀ hQ₁
  let c := 1-Q
  have hc : 0<c := sub_pos.mpr hQ₁
  refine ⟨C,hC,12/c+4*C,by positivity,?_⟩
  intro q hq ε hε hε' hSmall a g x y ha hg hx hy i j
  have hGap : 0<1-q := sub_pos.mpr (hq.2.trans_lt hQ₁)
  have ha₀ : c/2≤a := by unfold c; linarith only [hq.2,(abs_le.mp ha).1,hε']
  have haPos : 0<a := (div_pos hc (by norm_num)).trans_le ha₀
  have hNum := h 0 ⟨le_rfl,hQ₀⟩ ε hε hε' 1 (1/3) (1/3) x y
    (by simpa using hε) (by simpa using hε) (by simpa using hε) hx hy i j
  have hDen := h q hq ε hε hε' a ((1-q)/3) ((1-q)/3) x y ha
    (by simpa using hε) (by simpa using hε) hx hy i j
  have hCratio : |g*(1-q)/a-1|≤4*ε/c := by
    rw [show g*(1-q)/a-1=((g-1)*(1-q)+((1-q)-a))/a by field_simp [haPos.ne']; ring,
      abs_div,abs_of_pos haPos]
    have hTot :
        |(g-1)*(1-q)+((1-q)-a)|≤2*ε := by
      have ht : |(g-1)*(1-q)|≤ε := by
        rw [abs_mul,abs_of_pos hGap]
        exact (mul_le_mul_of_nonneg_right hg hGap.le).trans (mul_le_of_le_one_right hε (by linarith [hq.1]))
      have hr : |(1-q)-a|≤ε := by rwa [abs_sub_comm]
      exact (abs_add_le _ _).trans ((add_le_add ht hr).trans_eq (by ring))
    exact (div_le_div₀ (by positivity) hTot (div_pos hc (by norm_num)) ha₀).trans_eq (by ring)
  have hDiff := abs_growingDensity_scaled_ratio_sub_le
    (n:=kernelInteriorTransfer 0 1 (1/3) (1/3) x y i j)
    (kernelReferenceTransfer_pos le_rfl zero_lt_one i j)
    (kernelReferenceTransfer_pos hq.1 (hq.2.trans_lt hQ₁) i j) (by positivity : 0≤4*ε/c)
    (mul_nonneg hC hε) hSmall (by simpa using hNum) hDen hCratio
  unfold growingDensityRootBranchTransferRatio
  rw [growingDensityFrozenPinDistinguishedRatio_eq_transfer_div hq.1 (hq.2.trans_lt hQ₁)]
  rw [show (12/c+4*C)*ε=3*(4*ε/c)+4*(C*ε) by ring]
  exact hDiff

end NHBandPoisson
