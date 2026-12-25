module

public import NHBandPoisson.GrowingDensityPinnedSignWindowSlicing

/-! A central pair readout can be centered at any interior transfer,
independently of the location of the deleted-row pin. -/

@[expose] public noncomputable section

open Filter Set
open scoped BigOperators Topology Matrix

namespace NHBandPoisson

def growingDensityPinnedTransversePairMean {m : ℕ} (W : ℕ) (r : Fin (m+2)) (q : ℝ)
    (y : Fin (m+1) → ℝ) (x : KernelFullTable (m+1)) (a : Fin m) (f : Fin 2 → Fin 2 → ℝ) : ℝ :=
  let t := growingDensityPinnedTransverseSignWeight W r q y x
  (∑ s,t s*f (s a.castSucc) (s a.succ))/(∑ s,t s)

theorem exists_growingDensityPinnedTransversePairMean_widthRate {Q : ℝ} (hQ₀ : 0≤Q) (hQ₁ : Q<1)
    (D C : ℝ) (hD : 0≤D) (hC : 0≤C) :
    ∃ a>0, ∀ᶠ W : ℕ in atTop,
      let k := growingDensitySignWindowPadding a W
      ∀ q∈Icc 0 Q, ∀ m : ℕ, ∀ (r : Fin (m+2)) (a : Fin m),
      k≤a.val → a.val+k<m →
      ∀ y : Fin (m+1) → ℝ, (∀ e,|y e|≤D) → ∀ x : KernelFullTable (m+1),
      (∀ u : Fin m, u.val ≤ a.val+k → a.val ≤ u.val+k → ∀ i j,
        |growingDensityPinnedTransverseInteriorTransfer W r q y x u i j-kernelReferenceTransfer q i j|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q i j) →
      (0<∑ s,growingDensityPinnedTransverseSignWeight W r q y x s) →
      ∀ (f : Fin 2 → Fin 2 → ℝ) (B : ℝ), (∀ i j,|f i j|≤B) →
      |growingDensityPinnedTransversePairMean W r q y x a f-growingDensityPerronPairExpectation q f|≤
        20*B*(W:ℝ)^(-(1:ℝ)/40) := by
  obtain ⟨a,ha,hFull⟩ := exists_growingDensity_fullSignWindow_widthRate hQ₀ hQ₁
  refine ⟨a,ha,?_⟩
  filter_upwards [hFull C hC] with W hFull
  intro k q hq m r i hiL hiR y hy x hTransfer hMass f B hB
  have hRun (m l b : ℕ) (hm : m=(l+k)+(k+b+1))
      (r : Fin (m+2)) (i : Fin m) (hi : i.val=l+k)
      (y : Fin (m+1) → ℝ) (hy : ∀ e,|y e|≤D) (x : KernelFullTable (m+1))
      (hT : ∀ u : Fin m, u.val ≤ i.val+k → i.val ≤ u.val+k → ∀ a b,
        |growingDensityPinnedTransverseInteriorTransfer W r q y x u a b-kernelReferenceTransfer q a b|≤
          C*(W:ℝ)^(-(1:ℝ)/20)*kernelReferenceTransfer q a b)
      (hZ : 0<∑ s,growingDensityPinnedTransverseSignWeight W r q y x s) :
      |growingDensityPinnedTransversePairMean W r q y x i f-growingDensityPerronPairExpectation q f|≤
        20*B*(W:ℝ)^(-(1:ℝ)/40) := by
    subst m
    have hMid : i=growingDensitySignWindowMiddle (l+k) (k+b) := Fin.ext hi
    subst i
    let T := growingDensityPinnedTransverseInteriorTransfer W r q y x
    let L := growingDensityPinnedTransverseStart W r q y x
    let R := growingDensityPinnedTransverseEnd W r q y x
    obtain ⟨hL,hR,hT₀⟩ := growingDensityPinnedTransverseSignFactors_nonneg r q D
      hq.1 (hq.2.trans hQ₁.le) hD y hy x
    obtain ⟨A₀,A,C,C₀,hSplit,hSlice,hPre,hPost⟩ := growingDensity_exists_signWindow_split (l:=l) (k:=k) (r:=b) T
    change 0<∑ s,growingDensityTransferSignWeight L R T s at hZ
    change |growingDensitySignWindowExpectation L R T f-growingDensityPerronPairExpectation q f|≤_
    rw [← hSplit] at hZ ⊢
    refine hFull q hq l b A₀ C₀ (fun o i j ↦ hPre o i j (fun u ↦ hT₀ u i j))
      (fun o i j ↦ hPost o i j (fun u ↦ hT₀ u i j)) L R hL hR A
      (T (growingDensitySignWindowMiddle (l+k) (k+b))) C ?_ hZ f B hB
    intro u a b₀
    rw [hSlice]
    apply hT
    · change l+u.val≤l+k+k
      have := u.isLt
      omega
    · change l+k≤l+u.val+k
      omega
  let l := i.val-k
  let b := m-(i.val+k+1)
  exact hRun m l b (by unfold l b; omega) r i (by unfold l; omega) y hy x hTransfer hMass

end NHBandPoisson
