/-
Copyright (c) 2026 Joshua Fadelle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Fadelle
-/
module

public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.LiminfLimsup

/-!
# Γ-convergence

This file formalizes Γ-convergence.

TODO

-/

@[expose] public section

open Filter Set

-- TODO: upstream to `Mathlib/Order/Filter/Bases/Basic.lean` (e.g. via `to_dual`)
protected theorem Filter.HasBasis.biSup_mem {ι X β : Type*} [CompleteLattice β]
    {l : Filter X} {p : ι → Prop} {s : ι → Set X} {f : Set X → β}
    (h : l.HasBasis p s) (hf : Antitone f) :
    ⨆ t ∈ l, f t = ⨆ i, ⨆ (_ : p i), f (s i) :=
  h.biInf_mem hf.dual_right

namespace GammaConvergence

variable {ι X β : Type*} [CompleteLattice β]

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

variable {F : ι → X → β} {l : Filter ι} {l' : Filter X} {b : β}

theorem GammaTendsto.gammaLiminf_eq_gammaLimsup (h : GammaTendsto F l l' b) :
    gammaLiminf F l l' = gammaLimsup F l l' :=
  h.gammaLiminf_eq.trans h.gammaLimsup_eq.symm

theorem GammaTendsto.unique {a b : β} (ha : GammaTendsto F l l' a) (hb : GammaTendsto F l l' b) :
    a = b :=
  ha.gammaLiminf_eq.symm.trans hb.gammaLiminf_eq

theorem gammaLiminf_le_gammaLimsup (F : ι → X → β) (l : Filter ι) [NeBot l] (l' : Filter X) :
    gammaLiminf F l l' ≤ gammaLimsup F l l' := by
  unfold gammaLiminf gammaLimsup
  apply iSup₂_mono
  intro U _
  exact liminf_le_limsup

theorem gammaTendsto_of_le_gammaLiminf_of_gammaLimsup_le
    [NeBot l] (hinf : b ≤ gammaLiminf F l l') (hsup : gammaLimsup F l l' ≤ b) :
    GammaTendsto F l l' b := by
  have := gammaLiminf_le_gammaLimsup F l l'
  exact ⟨le_antisymm (this.trans hsup) hinf, le_antisymm hsup (hinf.trans this)⟩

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
  exact liminf_le_liminf (Eventually.of_forall fun _ ↦ biInf_mono hUV)

theorem antitone_limsup_biInf (F : ι → X → β) (l : Filter ι) :
    Antitone fun U : Set X ↦ limsup (fun i ↦ ⨅ y ∈ U, F i y) l := by
  intro U V hUV
  exact limsup_le_limsup (Eventually.of_forall fun _ ↦ biInf_mono hUV)

@[simp]
theorem gammaLiminf_principal (s : Set X) :
    gammaLiminf F l (𝓟 s) = liminf (fun i ↦ ⨅ y ∈ s, F i y) l := by
  unfold gammaLiminf
  simp_rw [mem_principal]
  -- the supremum of an antitone function over super sets of 's' is attained at 's'
  exact biSup_ge_eq_of_antitone (antitone_liminf_biInf F l) s

@[simp]
theorem gammaLimsup_principal (s : Set X) :
    gammaLimsup F l (𝓟 s) = limsup (fun i ↦ ⨅ y ∈ s, F i y) l := by
  unfold gammaLimsup
  simp_rw [mem_principal]
  -- the supremum of an antitone function over super sets of 's' is attained at 's'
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

theorem gammaLiminf_map_eq_gammaLiminf_comp {γ : Type*} (u : γ → X) (m : Filter γ) :
    gammaLiminf F l (map u m) = gammaLiminf (fun i ↦ F i ∘ u) l m := by
  have hb : (map u m).HasBasis (· ∈ m) (u '' ·) := m.basis_sets.map u
  unfold gammaLiminf
  -- the supremum of an antitone function over a filter is attained along a basis
  rw [hb.biSup_mem (antitone_liminf_biInf F l)]
  simp_rw [iInf_image]
  rfl

theorem gammaLimsup_map_eq_gammaLimsup_comp {γ : Type*} (u : γ → X) (m : Filter γ) :
    gammaLimsup F l (map u m) = gammaLimsup (fun i ↦ F i ∘ u) l m := by
  have hb : (map u m).HasBasis (· ∈ m) (u '' ·) := m.basis_sets.map u
  unfold gammaLimsup
  -- the supremum of an antitone function over a filter is attained along a basis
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

end GammaConvergence
