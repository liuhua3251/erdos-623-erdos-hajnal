/-
Copyright 2026 liuhua.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Pointing maps: an indexed form of Kuratowski's free-set construction

A map `G : Finset X → ℕ → Option X` *points into* every `(n + 1)`-element subset of `X`
(`SetMapping.Pointing n G`) if each such set `S` contains an element `x` that `G` produces, for
some index `k`, from the other `n` elements of `S`.

* If `X` is countable, `G A k` can be taken to be the `k`-th element of an injective enumeration
  of `X`; it points into every singleton (`exists_pointing_zero`).
* If `X` carries a linear order whose proper initial segments `Iio β` all have maps pointing into
  their `(n + 1)`-element subsets `G_β`, then `G A k := G_β (A \ {β}) k` with `β = max A` points
  into every `(n + 2)`-element subset of `X` (`exists_pointing_succ`): for `|S| = n + 2` and
  `β = max S`, the set `S \ {β}` lies in `Iio β`, and removing a pointed element `x ≠ β` does not
  change the maximum.

Well-ordering a set of cardinality `ℵ_(n+1)` with order type `ω_(n+1)` makes every proper initial
segment of cardinality at most `ℵ_n`, so induction gives `exists_pointing`: every type of
cardinality at most `ℵ_n` has a map pointing into all of its `(n + 1)`-element subsets. The
unrestricted index `k` replaces the finite sets of Kuratowski's theorem (C. Kuratowski, *Sur une
caractérisation des alephs*, Fund. Math. 38 (1951)); `SetMapping.hasSetMapping_of_pointing`
encodes it in the size of a finite set.
-/

open Cardinal Set
open scoped Cardinal Ordinal

namespace SetMapping

universe u

/-- `G` *points into* every `(n + 1)`-element set: each `S` with `n + 1` elements contains an
element `x` such that `G A k = some x` for some index `k`, where `A = S \ {x}` (described by its
elements, so that no decidability instance is involved). -/
def Pointing {X : Type u} (n : ℕ) (G : Finset X → ℕ → Option X) : Prop :=
  ∀ S : Finset X, S.card = n + 1 →
    ∃ x ∈ S, ∃ k : ℕ, ∀ A : Finset X, (∀ y, y ∈ A ↔ y ∈ S ∧ y ≠ x) → G A k = some x

/-- A pointing map pulls back along an injection. -/
theorem Pointing.comap {X Z : Type u} {n : ℕ} {G : Finset Z → ℕ → Option Z} (hG : Pointing n G)
    (i : X ↪ Z) : Pointing n (fun A k => (G (A.map i) k).bind (Function.partialInv i)) := by
  intro S hS
  obtain ⟨z, hz, k, hk⟩ := hG (S.map i) (by rw [Finset.card_map, hS])
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
  refine ⟨x, hx, k, fun A hA => ?_⟩
  have h : G (A.map i) k = some (i x) := by
    apply hk
    intro z
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ((hA y).1 hy).1, rfl⟩, fun h => ((hA y).1 hy).2 (i.injective h)⟩
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      exact ⟨y, (hA y).2 ⟨hy, fun h => hne (h ▸ rfl)⟩, rfl⟩
  simp only [h, Option.bind_some]
  exact Function.partialInv_left i.injective x

/-- A countable type has a map pointing into all of its singletons: `G A k` is the element with
index `k` in an injective enumeration. -/
theorem exists_pointing_zero {X : Type u} (hX : #X ≤ ℵ₀) :
    ∃ G : Finset X → ℕ → Option X, Pointing 0 G := by
  have : Countable X := Cardinal.mk_le_aleph0_iff.1 hX
  obtain ⟨e, he⟩ := Countable.exists_injective_nat X
  refine ⟨fun _ k => Function.partialInv e k, fun S hS => ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
  exact ⟨x, Finset.mem_singleton_self x, e x, fun _ _ => Function.partialInv_left he x⟩

/-- The successor step. If every proper initial segment `Iio β` of a linear order has a map
pointing into its `(n + 1)`-element subsets, then `G A k := G_β (A \ {β}) k` with `β = max A`
points into every `(n + 2)`-element subset. -/
theorem exists_pointing_succ {Z : Type u} [LinearOrder Z] {n : ℕ}
    (h : ∀ β : Z, ∃ G : Finset (Iio β) → ℕ → Option (Iio β), Pointing n G) :
    ∃ G : Finset Z → ℕ → Option Z, Pointing (n + 1) G := by
  classical
  choose Gβ hGβ using h
  refine ⟨fun A k => if hA : A.Nonempty then
      (Gβ (A.max' hA) ((A.erase (A.max' hA)).subtype (· ∈ Iio (A.max' hA))) k).map Subtype.val
    else none, ?_⟩
  intro S hS
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  set β := S.max' hne with hβ
  set S' : Finset (Iio β) := (S.erase β).subtype (· ∈ Iio β) with hS'def
  have hmemS' : ∀ y : Iio β, y ∈ S' ↔ (y : Z) ∈ S := by
    intro y
    rw [hS'def, Finset.mem_subtype, Finset.mem_erase]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt y.2, h⟩⟩
  have hcard : S'.card = n + 1 := by
    rw [hS'def, Finset.card_subtype, Finset.filter_true_of_mem,
      Finset.card_erase_of_mem (Finset.max'_mem _ _), hS, Nat.add_sub_cancel]
    intro y hy
    rw [Finset.mem_erase] at hy
    exact lt_of_le_of_ne (Finset.le_max' _ _ hy.2) hy.1
  obtain ⟨x, hx, k, hk⟩ := hGβ β S' hcard
  refine ⟨x, (hmemS' x).1 hx, k, fun A hA => ?_⟩
  have hβA : β ∈ A := (hA β).2 ⟨Finset.max'_mem _ _, (ne_of_lt x.2).symm⟩
  have hAne : A.Nonempty := ⟨β, hβA⟩
  have hmax : A.max' hAne = β := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun y hy => Finset.le_max' _ _ ((hA y).1 hy).1
    · exact Finset.le_max' _ _ hβA
  simp only [hAne, ↓reduceDIte]
  rw [hmax]
  have hA' : ∀ y : Iio β, y ∈ (A.erase β).subtype (· ∈ Iio β) ↔ y ∈ S' ∧ y ≠ x := by
    intro y
    rw [Finset.mem_subtype, Finset.mem_erase, hA, hmemS']
    constructor
    · rintro ⟨-, hyS, hyx⟩
      exact ⟨hyS, fun h => hyx (congrArg Subtype.val h)⟩
    · rintro ⟨hyS, hyx⟩
      exact ⟨ne_of_lt y.2, hyS, fun h => hyx (Subtype.ext h)⟩
  rw [hk _ hA']
  rfl

/-- **Indexed Kuratowski lemma.** Every type of cardinality at most `ℵ_n` has a map pointing into
all of its `(n + 1)`-element subsets. The successor step well-orders a type of cardinality
`ℵ_(n+1)` with order type `ω_(n+1)` (`(ℵ_ (n + 1)).ord.ToType`), whose proper initial segments
have cardinality at most `ℵ_n`, and pulls the result back along an injection. -/
theorem exists_pointing : ∀ (n : ℕ) (X : Type u), #X ≤ ℵ_ n →
    ∃ G : Finset X → ℕ → Option X, Pointing n G
  | 0, X, hX => exists_pointing_zero (by simpa [Cardinal.aleph_zero] using hX)
  | n + 1, X, hX => by
    have hZ : #(ℵ_ ((n : Ordinal) + 1)).ord.ToType = ℵ_ ((n : Ordinal) + 1) :=
      Cardinal.mk_ord_toType _
    have hsmall : ∀ β : (ℵ_ ((n : Ordinal) + 1)).ord.ToType, #(Iio β) ≤ ℵ_ n := by
      intro β
      have h := Cardinal.mk_Iio_lt β (by rw [hZ, Ordinal.type_toType])
      have h' : #(Iio β) < Order.succ (ℵ_ (n : Ordinal)) := by
        rw [Cardinal.succ_aleph]
        exact h.trans_eq hZ
      exact Order.lt_succ_iff.1 h'
    obtain ⟨G, hG⟩ := exists_pointing_succ (fun β => exists_pointing n _ (hsmall β))
    obtain ⟨i⟩ := (Cardinal.le_def X _).1 (by rw [hZ]; simpa using hX)
    exact ⟨_, hG.comap i⟩

end SetMapping
