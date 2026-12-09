/-
Copyright (c) 2026 Joshua Fadelle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Fadelle
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Order.LiminfLimsup

/-!
# Γ-convergence

This file formalizes Γ-convergence.

TODO

-/

@[expose] public section

open Filter Topology Set

-- TODO: upstream to `Mathlib/Order/Filter/Bases/Basic.lean` (e.g. via `to_dual`)
protected theorem Filter.HasBasis.biSup_mem {ι X β : Type*} [CompleteLattice β]
    {l : Filter X} {p : ι → Prop} {s : ι → Set X} {f : Set X → β}
    (h : l.HasBasis p s) (hf : Antitone f) :
    ⨆ t ∈ l, f t = ⨆ i, ⨆ (_ : p i), f (s i) :=
  h.biInf_mem hf.dual_right

variable {ι X β : Type*} {F : ι → X → β} {l : Filter ι} {l' : Filter X} {b : β}

section CompleteLattice

variable [CompleteLattice β]

/-! ### Definitions -/

/-- The Γ-lower limit of a family of functions `F : ι → X → β`
along a filter `l : Filter ι`, with respect to a filter `l' : Filter X`. -/
noncomputable def gammaLiminf (F : ι → X → β) (l : Filter ι) (l' : Filter X) : β :=
  ⨆ U ∈ l', liminf (fun i ↦ ⨅ y ∈ U, F i y) l

/-- The Γ-upper limit of a family of functions `F : ι → X → β`
along a filter `l : Filter ι`, with respect to a filter `l' : Filter X`. -/
noncomputable def gammaLimsup (F : ι → X → β) (l : Filter ι) (l' : Filter X) : β :=
  ⨆ U ∈ l', limsup (fun i ↦ ⨅ y ∈ U, F i y) l

/-- The family of functions `F : ι → X → β` Γ-converges to `b : β`
along a filter `l : Filter ι`, with respect to a filter `l' : Filter X`. -/
structure GammaTendsto (F : ι → X → β) (l : Filter ι) (l' : Filter X) (b : β) : Prop where
  gammaLiminf_eq : gammaLiminf F l l' = b
  gammaLimsup_eq : gammaLimsup F l l' = b

/-! ### Basic properties -/

theorem GammaTendsto.gammaLiminf_eq_gammaLimsup (h : GammaTendsto F l l' b) :
    gammaLiminf F l l' = gammaLimsup F l l' :=
  h.gammaLiminf_eq.trans h.gammaLimsup_eq.symm

theorem GammaTendsto.unique {a b : β} (ha : GammaTendsto F l l' a) (hb : GammaTendsto F l l' b) :
    a = b :=
  ha.gammaLiminf_eq.symm.trans hb.gammaLiminf_eq

theorem gammaLiminf_le_gammaLimsup (F : ι → X → β) (l : Filter ι) [NeBot l] (l' : Filter X) :
    gammaLiminf F l l' ≤ gammaLimsup F l l' := by
  refine iSup₂_mono fun U _ ↦ ?_
  exact liminf_le_limsup

theorem gammaTendsto_of_le_gammaLiminf_of_gammaLimsup_le
    [NeBot l] (hinf : b ≤ gammaLiminf F l l') (hsup : gammaLimsup F l l' ≤ b) :
    GammaTendsto F l l' b := by
  have := gammaLiminf_le_gammaLimsup F l l'
  exact ⟨le_antisymm (this.trans hsup) hinf, le_antisymm hsup (hinf.trans this)⟩

/-! ### Monotonicity -/

theorem antitone_gammaLiminf (F : ι → X → β) (l : Filter ι) : Antitone (gammaLiminf F l) := by
  intro l₁ l₂ h
  unfold gammaLiminf
  exact biSup_mono h

theorem antitone_gammaLimsup (F : ι → X → β) (l : Filter ι) : Antitone (gammaLimsup F l) := by
  intro l₁ l₂ h
  unfold gammaLimsup
  exact biSup_mono h

theorem antitone_liminf_biInf (F : ι → X → β) (l : Filter ι) :
    Antitone fun U : Set X ↦ liminf (fun i ↦ ⨅ y ∈ U, F i y) l := by
  intro U V hUV
  refine liminf_le_liminf ?_
  filter_upwards with i
  exact biInf_mono hUV

theorem antitone_limsup_biInf (F : ι → X → β) (l : Filter ι) :
    Antitone fun U : Set X ↦ limsup (fun i ↦ ⨅ y ∈ U, F i y) l := by
  intro U V hUV
  refine limsup_le_limsup ?_
  filter_upwards with i
  exact biInf_mono hUV

/-- The Γ-lower limit is antitone in the index filter `l`. -/
theorem gammaLiminf_le_gammaLiminf_of_le {l₁ l₂ : Filter ι} (h : l₁ ≤ l₂) :
    gammaLiminf F l₂ l' ≤ gammaLiminf F l₁ l' := by
  refine iSup₂_mono fun U _ ↦ ?_
  exact liminf_le_liminf_of_le h

/-- The Γ-upper limit is monotone in the index filter `l`. -/
theorem gammaLimsup_le_gammaLimsup_of_le {l₁ l₂ : Filter ι} (h : l₁ ≤ l₂) :
    gammaLimsup F l₁ l' ≤ gammaLimsup F l₂ l' := by
  refine iSup₂_mono fun U _ ↦ ?_
  exact limsup_le_limsup_of_le h

/-- Γ-convergence passes to finer index filters `l₁ ≤ l₂`. -/
theorem GammaTendsto.mono_left {l₁ l₂ : Filter ι} [NeBot l₁] (h : GammaTendsto F l₂ l' b)
    (hl : l₁ ≤ l₂) : GammaTendsto F l₁ l' b :=
  gammaTendsto_of_le_gammaLiminf_of_gammaLimsup_le
    (h.gammaLiminf_eq ▸ gammaLiminf_le_gammaLiminf_of_le hl)
    (h.gammaLimsup_eq ▸ gammaLimsup_le_gammaLimsup_of_le hl)

/-- The Γ-lower limit is monotone in the family `F`. -/
theorem gammaLiminf_le_gammaLiminf {G : ι → X → β} (h : ∀ᶠ i in l, F i ≤ G i) :
    gammaLiminf F l l' ≤ gammaLiminf G l l' := by
  refine iSup₂_mono fun U _ ↦ ?_
  refine liminf_le_liminf ?_
  filter_upwards [h] with i hFGi
  refine iInf₂_mono fun x _ ↦ ?_
  exact hFGi x

/-- The Γ-upper limit is monotone in the family `F`. -/
theorem gammaLimsup_le_gammaLimsup {G : ι → X → β} (h : ∀ᶠ i in l, F i ≤ G i) :
    gammaLimsup F l l' ≤ gammaLimsup G l l' := by
  refine iSup₂_mono fun U _ ↦ ?_
  refine limsup_le_limsup ?_
  filter_upwards [h] with i hFGi
  refine iInf₂_mono fun x _ ↦ ?_
  exact hFGi x

/-! ### Special filters -/

@[simp]
theorem gammaLiminf_principal (s : Set X) :
    gammaLiminf F l (𝓟 s) = liminf (fun i ↦ ⨅ y ∈ s, F i y) l := by
  unfold gammaLiminf
  simp_rw [mem_principal]
  exact biSup_ge_eq_of_antitone (antitone_liminf_biInf F l) s

@[simp]
theorem gammaLimsup_principal (s : Set X) :
    gammaLimsup F l (𝓟 s) = limsup (fun i ↦ ⨅ y ∈ s, F i y) l := by
  unfold gammaLimsup
  simp_rw [mem_principal]
  exact biSup_ge_eq_of_antitone (antitone_limsup_biInf F l) s

@[simp]
theorem gammaLiminf_pure (x : X) : gammaLiminf F l (pure x) = liminf (fun i ↦ F i x) l := by
  rw [← principal_singleton, gammaLiminf_principal]
  simp

@[simp]
theorem gammaLimsup_pure (x : X) : gammaLimsup F l (pure x) = limsup (fun i ↦ F i x) l := by
  rw [← principal_singleton, gammaLimsup_principal]
  simp

@[simp]
theorem gammaLiminf_top : gammaLiminf F l ⊤ = liminf (fun i ↦ ⨅ y, F i y) l := by
  rw [← principal_univ, gammaLiminf_principal]
  simp

@[simp]
theorem gammaLimsup_top : gammaLimsup F l ⊤ = limsup (fun i ↦ ⨅ y, F i y) l := by
  rw [← principal_univ, gammaLimsup_principal]
  simp

@[simp]
theorem gammaLiminf_bot : gammaLiminf F l ⊥ = ⊤ := by
  rw [← principal_empty, gammaLiminf_principal]
  simp

/-- Unlike `gammaLiminf_bot`, this needs `l ≠ ⊥` since along `l = ⊥` every limsup is `⊥`. -/
@[simp]
theorem gammaLimsup_bot [NeBot l] : gammaLimsup F l ⊥ = ⊤ := by
  rw [← principal_empty, gammaLimsup_principal]
  simp

theorem gammaLiminf_map_eq_gammaLiminf_comp {γ : Type*} (u : γ → X) (m : Filter γ) :
    gammaLiminf F l (map u m) = gammaLiminf (fun i ↦ F i ∘ u) l m := by
  have hb : (map u m).HasBasis (· ∈ m) (u '' ·) := m.basis_sets.map u
  unfold gammaLiminf
  rw [hb.biSup_mem (antitone_liminf_biInf F l)]
  simp_rw [iInf_image]
  rfl

theorem gammaLimsup_map_eq_gammaLimsup_comp {γ : Type*} (u : γ → X) (m : Filter γ) :
    gammaLimsup F l (map u m) = gammaLimsup (fun i ↦ F i ∘ u) l m := by
  have hb : (map u m).HasBasis (· ∈ m) (u '' ·) := m.basis_sets.map u
  unfold gammaLimsup
  rw [hb.biSup_mem (antitone_limsup_biInf F l)]
  simp_rw [iInf_image]
  rfl

theorem liminf_biInf_le_gammaLiminf {s : Set X} (hs : s ∈ l') :
    liminf (fun i ↦ ⨅ y ∈ s, F i y) l ≤ gammaLiminf F l l' := by
  rw [← gammaLiminf_principal]
  exact antitone_gammaLiminf F l (le_principal_iff.mpr hs)

theorem limsup_biInf_le_gammaLimsup {s : Set X} (hs : s ∈ l') :
    limsup (fun i ↦ ⨅ y ∈ s, F i y) l ≤ gammaLimsup F l l' := by
  rw [← gammaLimsup_principal]
  exact antitone_gammaLimsup F l (le_principal_iff.mpr hs)

theorem liminf_iInf_le_gammaLiminf : liminf (fun i ↦ ⨅ y, F i y) l ≤ gammaLiminf F l l' := by
  rw [← gammaLiminf_top]
  exact antitone_gammaLiminf F l le_top

theorem limsup_iInf_le_gammaLimsup : limsup (fun i ↦ ⨅ y, F i y) l ≤ gammaLimsup F l l' := by
  rw [← gammaLimsup_top]
  exact antitone_gammaLimsup F l le_top

theorem gammaLiminf_le_liminf {x : X} (hx : pure x ≤ l') :
    gammaLiminf F l l' ≤ liminf (fun i ↦ F i x) l := by
  rw [← gammaLiminf_pure]
  exact antitone_gammaLiminf F l hx

theorem gammaLimsup_le_limsup {x : X} (hx : pure x ≤ l') :
    gammaLimsup F l l' ≤ limsup (fun i ↦ F i x) l := by
  rw [← gammaLimsup_pure]
  exact antitone_gammaLimsup F l hx

theorem gammaLiminf_join_le_liminf_gammaLiminf (L : Filter (Filter X)) :
    gammaLiminf F l (join L) ≤ liminf (fun g ↦ gammaLiminf F l g) L := by
  refine iSup₂_le fun U hU ↦ ?_
  refine le_liminf_of_le (h := ?_)
  filter_upwards [mem_join.mp hU] with g hg
  exact liminf_biInf_le_gammaLiminf hg

theorem gammaLimsup_join_le_liminf_gammaLimsup (L : Filter (Filter X)) :
    gammaLimsup F l (join L) ≤ liminf (fun g ↦ gammaLimsup F l g) L := by
  refine iSup₂_le fun U hU ↦ ?_
  refine le_liminf_of_le (h := ?_)
  filter_upwards [mem_join.mp hU] with g hg
  exact limsup_biInf_le_gammaLimsup hg

theorem gammaLiminf_bind_le_liminf_gammaLiminf {γ : Type*} (m : Filter γ) (L : γ → Filter X) :
    gammaLiminf F l (m.bind L) ≤ liminf (fun z ↦ gammaLiminf F l (L z)) m :=
  gammaLiminf_join_le_liminf_gammaLiminf (map L m)

theorem gammaLimsup_bind_le_liminf_gammaLimsup {γ : Type*} (m : Filter γ) (L : γ → Filter X) :
    gammaLimsup F l (m.bind L) ≤ liminf (fun z ↦ gammaLimsup F l (L z)) m :=
  gammaLimsup_join_le_liminf_gammaLimsup (map L m)

section Topology

variable [TopologicalSpace X]

-- TODO: upstream to `Mathlib/Topology/NhdsWithin.lean`
@[simp]
theorem nhdsWithin_bind_nhdsWithin (s : Set X) (x : X) :
    (𝓝[s] x).bind (𝓝[s] ·) = 𝓝[s] x :=
  Filter.ext fun _ ↦ eventually_mem_nhdsWithin_iff

/-! ### Lower semicontinuity of the Γ-limits -/

theorem gammaLiminf_nhdsWithin_le_liminf_gammaLiminf (s : Set X) (x : X) :
    gammaLiminf F l (𝓝[s] x) ≤ liminf (fun x' ↦ gammaLiminf F l (𝓝[s] x')) (𝓝[s] x) := by
  conv_lhs => rw [← nhdsWithin_bind_nhdsWithin]
  exact gammaLiminf_bind_le_liminf_gammaLiminf _ _

theorem gammaLimsup_nhdsWithin_le_liminf_gammaLimsup (s : Set X) (x : X) :
    gammaLimsup F l (𝓝[s] x) ≤ liminf (fun x' ↦ gammaLimsup F l (𝓝[s] x')) (𝓝[s] x) := by
  conv_lhs => rw [← nhdsWithin_bind_nhdsWithin]
  exact gammaLimsup_bind_le_liminf_gammaLimsup _ _

theorem semicontinuousWithinAt_gammaLiminf_nhdsWithin (s : Set X) (x : X) :
    SemicontinuousWithinAt (fun x y ↦ ¬ gammaLiminf F l (𝓝[s] x) ≤ y) s x := by
  rw [semicontinuousWithinAt_iff_frequently]
  push Not
  intro y hy
  exact (gammaLiminf_nhdsWithin_le_liminf_gammaLiminf s x).trans (liminf_le_of_frequently_le' hy)

theorem semicontinuousWithinAt_gammaLimsup_nhdsWithin (s : Set X) (x : X) :
    SemicontinuousWithinAt (fun x y ↦ ¬ gammaLimsup F l (𝓝[s] x) ≤ y) s x := by
  rw [semicontinuousWithinAt_iff_frequently]
  push Not
  intro y hy
  exact (gammaLimsup_nhdsWithin_le_liminf_gammaLimsup s x).trans (liminf_le_of_frequently_le' hy)

theorem semicontinuousOn_gammaLiminf_nhdsWithin (s : Set X) :
    SemicontinuousOn (fun x y ↦ ¬ gammaLiminf F l (𝓝[s] x) ≤ y) s :=
  fun x _ ↦ semicontinuousWithinAt_gammaLiminf_nhdsWithin s x

theorem semicontinuousOn_gammaLimsup_nhdsWithin (s : Set X) :
    SemicontinuousOn (fun x y ↦ ¬ gammaLimsup F l (𝓝[s] x) ≤ y) s :=
  fun x _ ↦ semicontinuousWithinAt_gammaLimsup_nhdsWithin s x

theorem gammaLiminf_nhds_le_liminf_gammaLiminf (x : X) :
    gammaLiminf F l (𝓝 x) ≤ liminf (fun x' ↦ gammaLiminf F l (𝓝 x')) (𝓝 x) := by
  simpa only [nhdsWithin_univ] using
    gammaLiminf_nhdsWithin_le_liminf_gammaLiminf (F := F) (l := l) univ x

theorem gammaLimsup_nhds_le_liminf_gammaLimsup (x : X) :
    gammaLimsup F l (𝓝 x) ≤ liminf (fun x' ↦ gammaLimsup F l (𝓝 x')) (𝓝 x) := by
  simpa only [nhdsWithin_univ] using
    gammaLimsup_nhdsWithin_le_liminf_gammaLimsup (F := F) (l := l) univ x

theorem semicontinuous_gammaLiminf_nhds :
    Semicontinuous (fun x y ↦ ¬ gammaLiminf F l (𝓝 x) ≤ y) := by
  simpa only [nhdsWithin_univ, semicontinuousOn_univ_iff] using
    semicontinuousOn_gammaLiminf_nhdsWithin (F := F) (l := l) univ

theorem semicontinuous_gammaLimsup_nhds :
    Semicontinuous (fun x y ↦ ¬ gammaLimsup F l (𝓝 x) ≤ y) := by
  simpa only [nhdsWithin_univ, semicontinuousOn_univ_iff] using
    semicontinuousOn_gammaLimsup_nhdsWithin (F := F) (l := l) univ

end Topology

end CompleteLattice

section CompleteLinearOrder

variable [CompleteLinearOrder β] [TopologicalSpace X]

theorem lowerSemicontinuousWithinAt_gammaLiminf_nhdsWithin (s : Set X) (x : X) :
    LowerSemicontinuousWithinAt (fun x ↦ gammaLiminf F l (𝓝[s] x)) s x := by
  simpa only [not_le] using
    semicontinuousWithinAt_gammaLiminf_nhdsWithin (F := F) (l := l) s x

theorem lowerSemicontinuousWithinAt_gammaLimsup_nhdsWithin (s : Set X) (x : X) :
    LowerSemicontinuousWithinAt (fun x ↦ gammaLimsup F l (𝓝[s] x)) s x := by
  simpa only [not_le] using
    semicontinuousWithinAt_gammaLimsup_nhdsWithin (F := F) (l := l) s x

theorem lowerSemicontinuousOn_gammaLiminf_nhdsWithin (s : Set X) :
    LowerSemicontinuousOn (fun x ↦ gammaLiminf F l (𝓝[s] x)) s :=
  fun x _ ↦ lowerSemicontinuousWithinAt_gammaLiminf_nhdsWithin s x

theorem lowerSemicontinuousOn_gammaLimsup_nhdsWithin (s : Set X) :
    LowerSemicontinuousOn (fun x ↦ gammaLimsup F l (𝓝[s] x)) s :=
  fun x _ ↦ lowerSemicontinuousWithinAt_gammaLimsup_nhdsWithin s x

theorem lowerSemicontinuous_gammaLiminf_nhds :
    LowerSemicontinuous fun x ↦ gammaLiminf F l (𝓝 x) := by
  simpa only [nhdsWithin_univ, lowerSemicontinuousOn_univ_iff] using
    lowerSemicontinuousOn_gammaLiminf_nhdsWithin (F := F) (l := l) univ

theorem lowerSemicontinuous_gammaLimsup_nhds :
    LowerSemicontinuous fun x ↦ gammaLimsup F l (𝓝 x) := by
  simpa only [nhdsWithin_univ, lowerSemicontinuousOn_univ_iff] using
    lowerSemicontinuousOn_gammaLimsup_nhdsWithin (F := F) (l := l) univ

end CompleteLinearOrder
