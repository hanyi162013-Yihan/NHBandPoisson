module

public import NHBandPoisson.PathSplitGeometry

/-! A collar around a cut has two halves, each of which is also a
prefix or suffix of one of the two cut paths. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {W L M h : ℕ}

def openCutCollarEmbedding (W : ℕ) (hL : 2*h≤L) (hM : 2*h≤M) :
    Site W (2*h+2*h) ↪ Site W (L+M) :=
  boxIntervalSiteEmbedding W (L-2*h) (by omega)

def openCutLeftCollarEmbedding (W : ℕ) (hL : 2*h≤L) : Site W (2*h) ↪ Site W L :=
  boxIntervalSiteEmbedding W (L-2*h) (by omega)

def openCutRightCollarEmbedding (W : ℕ) (hM : 2*h≤M) : Site W (2*h) ↪ Site W M :=
  boxIntervalSiteEmbedding W 0 (by omega)

def openCutNearCollarSites (W h : ℕ) : Finset (Site W (2*h+2*h)) :=
  Finset.univ.filter (fun x ↦ h≤x.1.val ∧ x.1.val<3*h)

theorem mem_openCutNearCollarSites {x : Site W (2*h+2*h)} :
    x∈openCutNearCollarSites W h ↔ h≤x.1.val ∧ x.1.val<3*h := by
  simp [openCutNearCollarSites]

theorem openCutCollar_leftHalf_comp (hL : 2*h≤L) (hM : 2*h≤M) :
    (pathSplitLeftEmbedding W (2*h) (2*h)).trans (openCutCollarEmbedding W hL hM) =
      (openCutLeftCollarEmbedding W hL).trans (pathSplitLeftEmbedding W L M) := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · apply Fin.ext
    change L-2*h+(0+x.1.val)=0+(L-2*h+x.1.val)
    omega
  · rfl

theorem openCutCollar_rightHalf_comp (hL : 2*h≤L) (hM : 2*h≤M) :
    (pathSplitRightEmbedding W (2*h) (2*h)).trans (openCutCollarEmbedding W hL hM) =
      (openCutRightCollarEmbedding W hM).trans (pathSplitRightEmbedding W L M) := by
  apply Function.Embedding.ext
  intro x
  apply Prod.ext
  · apply Fin.ext
    change L-2*h+(2*h+x.1.val)=L+(0+x.1.val)
    omega
  · rfl

theorem openCutLeftSite_dist_of_far (hL : 2*h≤L) (hM : 2*h≤M) (x : Site W L)
    (hFar : pathSplitLeftEmbedding W L M x∉(openCutNearCollarSites W h).map (openCutCollarEmbedding W hL hM)) :
    h≤L-1-x.1.val := by
  by_contra! hn
  have hx := x.1.isLt
  let y : Site W (2*h+2*h) := (⟨x.1.val-(L-2*h),by omega⟩,x.2)
  have hy : y∈openCutNearCollarSites W h := by
    apply mem_openCutNearCollarSites.mpr
    change h≤x.1.val-(L-2*h) ∧ x.1.val-(L-2*h)<3*h
    omega
  apply hFar
  apply Finset.mem_map.mpr
  refine ⟨y,hy,Prod.ext ?_ rfl⟩
  apply Fin.ext
  change L-2*h+(x.1.val-(L-2*h))=0+x.1.val
  omega

theorem openCutRightSite_dist_of_far (hL : 2*h≤L) (hM : 2*h≤M) (x : Site W M)
    (hFar : pathSplitRightEmbedding W L M x∉(openCutNearCollarSites W h).map (openCutCollarEmbedding W hL hM)) :
    h≤x.1.val := by
  by_contra! hn
  let y : Site W (2*h+2*h) := (⟨2*h+x.1.val,by omega⟩,x.2)
  have hy : y∈openCutNearCollarSites W h := by
    apply mem_openCutNearCollarSites.mpr
    change h≤2*h+x.1.val ∧ 2*h+x.1.val<3*h
    omega
  apply hFar
  apply Finset.mem_map.mpr
  refine ⟨y,hy,Prod.ext ?_ rfl⟩
  apply Fin.ext
  change L-2*h+(2*h+x.1.val)=L+x.1.val
  omega

theorem openCutNearCollarSites_dist_to_ends (x : Site W (2*h+2*h))
    (hx : x∈openCutNearCollarSites W h) : h≤blockDistanceToIntervalEnds x.1 := by
  obtain ⟨h₁,h₂⟩ := mem_openCutNearCollarSites.mp hx
  unfold blockDistanceToIntervalEnds
  exact le_min h₁ (by omega)

end NHBandPoisson
