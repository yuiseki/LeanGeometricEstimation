/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Taking one landmark for another, view after view

The attitude is known, so a view gives the vectors from the camera to the landmarks it sees. The camera is
believed to be off by `d`, always the same: every landmark it sees is then taken for the one at `+ d`. When does
this fit all views?

* `shifted_fits_iff`: **exactly if a landmark stands at `l + d` for every landmark `l` seen in any view.**
* `identifiable_iff`: so the views settle the position within a distance `D` exactly if every `d ≠ 0` up to `D` moves
  one landmark that was seen to where none stands.
* `more_views_help`: more landmarks seen never make it worse, and the same ones again never better
  (`repeated_view`).
* `all_seen_identifiable`: **seeing all of finitely many landmarks once is always enough.**
* `row_ambiguous`: in an even row, every number of views that leaves out the last landmark fits a camera one step
  off.
* `spacing_identifiable`: if the position is known better than the smallest distance between landmarks, one
  landmark is enough.
-/

namespace GeometricEstimation

variable {V : Type*} [AddCommGroup V] {κ : Type*}

/-- The views, from the camera positions `p k`: the vectors `m` to landmarks. They fit the positions `p'` if each
of them ends at some landmark. -/
def Fits (L : Set V) (m : κ → Set V) (p' : κ → V) : Prop := ∀ k, ∀ v ∈ m k, p' k + v ∈ L

/-- What is measured from `p k` when the landmarks `s k` are seen. -/
def view (s : κ → Set V) (p : κ → V) (k : κ) : Set V := (fun l => l - p k) '' s k

/-- **A camera that is off by `d` in all views.** -/
theorem shifted_fits_iff {L : Set V} {s : κ → Set V} {p : κ → V} (d : V) :
    Fits L (view s p) (fun k => p k + d) ↔ ∀ k, ∀ l ∈ s k, l + d ∈ L := by
  have e : ∀ k l, p k + d + (l - p k) = l + d := fun k l => by abel
  constructor
  · intro h k l hl
    have := h k _ ⟨l, hl, rfl⟩
    rwa [e] at this
  · rintro h k _ ⟨l, hl, rfl⟩
    dsimp only
    rw [e]
    exact h k l hl

/-- **When the views settle the position**, among the errors `d ∈ A` that are not excluded otherwise. -/
theorem identifiable_iff {L : Set V} {s : κ → Set V} {p : κ → V} (A : Set V) :
    (∀ d ∈ A, Fits L (view s p) (fun k => p k + d) → d = 0) ↔
      ∀ d ∈ A, d ≠ 0 → ∃ k, ∃ l ∈ s k, l + d ∉ L := by
  simp only [shifted_fits_iff]
  constructor
  · intro h d hd hne
    by_contra hc
    push Not at hc
    exact hne (h d hd hc)
  · intro h d hd hf
    by_contra hne
    obtain ⟨k, l, hl, hn⟩ := h d hd hne
    exact hn (hf k l hl)

/-- Seeing more excludes more. -/
theorem more_views_help {κ' : Type*} {L : Set V} {s : κ → Set V} {s' : κ' → Set V} {p : κ → V}
    {p' : κ' → V} (h : ⋃ k, s k ⊆ ⋃ k, s' k) {d : V}
    (hd : Fits L (view s' p') (fun k => p' k + d)) : Fits L (view s p) (fun k => p k + d) := by
  rw [shifted_fits_iff] at hd ⊢
  intro k l hl
  obtain ⟨k', hk'⟩ := Set.mem_iUnion.mp (h (Set.mem_iUnion.mpr ⟨k, hl⟩))
  exact hd k' l hk'

/-- **The same landmarks from elsewhere tell nothing new**: only the landmarks seen count, not how often or
from where. -/
theorem repeated_view {κ' : Type*} {L : Set V} {s : κ → Set V} {s' : κ' → Set V} {p : κ → V}
    {p' : κ' → V} (h : ⋃ k, s k = ⋃ k, s' k) (d : V) :
    Fits L (view s p) (fun k => p k + d) ↔ Fits L (view s' p') (fun k => p' k + d) :=
  ⟨more_views_help h.ge, more_views_help h.le⟩

/-- **All landmarks seen**, finitely many and at least one: no error fits. -/
theorem all_seen_identifiable [IsAddTorsionFree V] {L : Set V} (hf : L.Finite) (hne : L.Nonempty)
    {s : κ → Set V} {p : κ → V} (h : L ⊆ ⋃ k, s k) {d : V}
    (hd : Fits L (view s p) (fun k => p k + d)) : d = 0 := by
  rw [shifted_fits_iff] at hd
  have step : ∀ l ∈ L, l + d ∈ L := fun l hl => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (h hl)
    exact hd k l hk
  obtain ⟨l, hl⟩ := hne
  have hn : ∀ n : ℕ, l + n • d ∈ L := fun n => by
    induction n with
    | zero => simpa using hl
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact step _ ih
  by_contra h0
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => l + n • d) (fun a b hab => ?_) hn hf
  have hab := add_left_cancel hab
  have key : ∀ a b : ℕ, a < b → a • d = b • d → False := fun a b h e => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [add_assoc, add_nsmul, left_eq_add] at e
    refine h0 (IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero c)
      (AddCommute.all d 0) ?_)
    rw [nsmul_zero]; exact e
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h hab).elim
  · exact h
  · exact (key b a h hab.symm).elim

/-- **A row of landmarks at `0, d, …, n d`**: as long as the last one is not seen, a camera one step off fits
every view. -/
theorem row_ambiguous (d : V) (n : ℕ) {s : κ → Set V} (p : κ → V)
    (h : ∀ k, ∀ l ∈ s k, ∃ i < n, l = i • d) :
    Fits {l | ∃ i ≤ n, l = i • d} (view s p) (fun k => p k + d) := by
  rw [shifted_fits_iff]
  intro k l hl
  obtain ⟨i, hi, rfl⟩ := h k l hl
  exact ⟨i + 1, hi, by rw [succ_nsmul]⟩

/-- **Known better than the landmarks are apart**: one landmark settles the position. -/
theorem spacing_identifiable {W : Type*} [NormedAddCommGroup W] {L : Set W} {D : ℝ}
    (hL : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → D < ‖l' - l‖) {s : κ → Set W} {p : κ → W} {k : κ} {l : W}
    (hl : l ∈ s k) (hlL : l ∈ L) {d : W} (hd : ‖d‖ ≤ D)
    (h : Fits L (view s p) (fun k => p k + d)) : d = 0 := by
  by_contra h0
  have := hL l hlL _ ((shifted_fits_iff d).mp h k l hl) (by simpa using h0)
  rw [add_sub_cancel_left] at this
  linarith

end GeometricEstimation
