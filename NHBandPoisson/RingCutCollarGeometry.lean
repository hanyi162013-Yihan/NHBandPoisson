module

public import NHBandPoisson.OpenCutCollarGeometry
public import NHBandPoisson.SharedIntervalGreenComparison

/-! The collar of the periodic seam becomes a suffix and a prefix
when the ring is opened. -/

@[expose] public section

open MeasureTheory
open scoped Matrix Fin.IntCast Fin.NatCast Fin.CommRing

namespace NHBandPoisson

variable {W ℓ h : ℕ}

def ringCutCollarStart (hr : 2*h+2*h<ℓ) (hh : 0<h) : Fin ℓ :=
  ⟨ℓ-2*h,by omega⟩

def ringCutCollarEmbedding (W : ℕ) [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h) :
    Site W (2*h+2*h) ↪ Site W ℓ :=
  ringArcSiteEmbedding W (ringCutCollarStart hr hh) hr.le

def ringCutSuffixEmbedding (W : ℕ) (hr : 2*h+2*h<ℓ) : Site W (2*h) ↪ Site W ℓ :=
  boxIntervalSiteEmbedding W (ℓ-2*h) (by omega)

def ringCutPrefixEmbedding (W : ℕ) (hr : 2*h+2*h<ℓ) : Site W (2*h) ↪ Site W ℓ :=
  boxIntervalSiteEmbedding W 0 (by omega)

theorem ringCutCollarEmbedding_block_val [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h)
    (x : Site W (2*h+2*h)) :
    (ringCutCollarEmbedding W hr hh x).1.val=(ℓ-2*h+x.1.val)%ℓ := by
  let y : Fin ℓ := ⟨0+x.1.val,by have := x.1.isLt; omega⟩
  change (y+ringCutCollarStart hr hh).val=_
  rw [Fin.val_add]
  simp only [y,ringCutCollarStart,zero_add,Nat.add_comm]

theorem ringCutCollar_leftHalf_comp [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h) :
    (pathSplitLeftEmbedding W (2*h) (2*h)).trans (ringCutCollarEmbedding W hr hh) =
      ringCutSuffixEmbedding W hr := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · apply Fin.ext
    change (ringCutCollarEmbedding W hr hh (pathSplitLeftEmbedding W (2*h) (2*h) x)).1.val =
      ℓ-2*h+x.1.val
    rw [ringCutCollarEmbedding_block_val,pathSplitLeftEmbedding_block_val,Nat.mod_eq_of_lt]
    have := x.1.isLt
    omega
  · rfl

theorem ringCutCollar_rightHalf_comp [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h) :
    (pathSplitRightEmbedding W (2*h) (2*h)).trans (ringCutCollarEmbedding W hr hh) =
      ringCutPrefixEmbedding W hr := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · apply Fin.ext
    change (ringCutCollarEmbedding W hr hh (pathSplitRightEmbedding W (2*h) (2*h) x)).1.val =
      0+x.1.val
    have hx : x.1.val<ℓ := by have := x.1.isLt; omega
    rw [ringCutCollarEmbedding_block_val,pathSplitRightEmbedding_block_val,
      show ℓ-2*h+(2*h+x.1.val)=x.1.val+ℓ by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hx,zero_add]
  · rfl

theorem ringCutSite_dist_of_far [NeZero ℓ] (hr : 2*h+2*h<ℓ) (hh : 0<h)
    (x : Site W ℓ) (hx : x∉(openCutNearCollarSites W h).map (ringCutCollarEmbedding W hr hh)) :
    h≤x.1.val ∧ h≤ℓ-1-x.1.val := by
  have hval := x.1.isLt
  constructor
  · by_contra! hn
    let y : Site W (2*h+2*h) := (⟨2*h+x.1.val,by omega⟩,x.2)
    apply hx
    refine Finset.mem_map.mpr ⟨y,mem_openCutNearCollarSites.mpr ?_,Prod.ext ?_ rfl⟩
    · change h≤2*h+x.1.val ∧ 2*h+x.1.val<3*h
      omega
    · apply Fin.ext
      rw [ringCutCollarEmbedding_block_val]
      change (ℓ-2*h+(2*h+x.1.val))%ℓ=x.1.val
      rw [show ℓ-2*h+(2*h+x.1.val)=x.1.val+ℓ by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hval]
  · by_contra! hn
    let y : Site W (2*h+2*h) := (⟨x.1.val-(ℓ-2*h),by omega⟩,x.2)
    apply hx
    refine Finset.mem_map.mpr ⟨y,mem_openCutNearCollarSites.mpr ?_,Prod.ext ?_ rfl⟩
    · change h≤x.1.val-(ℓ-2*h) ∧ x.1.val-(ℓ-2*h)<3*h
      omega
    · apply Fin.ext
      rw [ringCutCollarEmbedding_block_val]
      change (ℓ-2*h+(x.1.val-(ℓ-2*h)))%ℓ=x.1.val
      rw [show ℓ-2*h+(x.1.val-(ℓ-2*h))=x.1.val by omega,Nat.mod_eq_of_lt hval]

theorem exists_ringCutInteriorSite {m : ℕ} (hr : 2*h+2*h<m+3) (hh : 0<h)
    (x : Site W (m+3)) (hx : x∉(openCutNearCollarSites W h).map (ringCutCollarEmbedding W hr hh)) :
    ∃ y : Site W (m+1), boxIntervalSiteEmbedding W 1 (by omega : 1+(m+1)≤m+3) y=x ∧
      h-1≤blockDistanceToIntervalEnds y.1 := by
  obtain ⟨h₁,h₂⟩ := ringCutSite_dist_of_far hr hh x hx
  let y : Site W (m+1) := (⟨x.1.val-1,by omega⟩,x.2)
  refine ⟨y,Prod.ext ?_ rfl,?_⟩
  · apply Fin.ext
    change 1+(x.1.val-1)=x.1.val
    omega
  · unfold blockDistanceToIntervalEnds
    change h-1≤min (x.1.val-1) (m+1-1-(x.1.val-1))
    exact le_min (by omega) (by omega)

theorem measurePreserving_cutPeriodicWrap (W ℓ : ℕ) :
    MeasurePreserving (cutPeriodicWrap (W := W) (ℓ := ℓ))
      (matrixLaw W ℓ) (openMatrixLaw W ℓ) :=
  ⟨(continuous_cutPeriodicWrap W ℓ).measurable,matrixLaw_map_cutPeriodicWrap W ℓ⟩

end NHBandPoisson
