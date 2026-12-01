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

public import Erdos623ErdosHajnal.Pointing
public import Mathlib.Data.Finset.Preimage

@[expose] public section

/-!
# From pointing maps to set mappings without infinite independent sets

`SetMapping.HasSetMapping X` is the conclusion of the Erdős–Hajnal theorem for `X`: there is
`f : Finset X → X` with `f A ∉ A` for every finite `A` such that every infinite `Y ⊆ X` contains a
finite `B` with `f B ∈ Y` (so no infinite set is independent for `f`).

Let `X` be an infinite well-ordered type and `G` a map pointing into all `(N + 1)`-element subsets
of `X`. For a finite set `B` let `low N B` be its `N` smallest elements, and let `f B := x` if
`G (low N B) (#B - N) = some x` with `x ∉ B`, and otherwise any element outside `B`. Then `f B ∉ B`
always. Given an infinite `Y ⊆ X`, the elements of `Y` having infinitely many elements of `Y`
above them form an infinite set (in a well-order, the least element of an infinite set has all the
others above it). Choose `N + 1` of them as `S`, let `x ∈ S` and `k` be given by `G`, and take
`B = (S \ {x}) ∪ C` for `k` elements `C` of `Y` above `max S`. Then `low N B = S \ {x}` and
`#B - N = k`, so `f B = x ∈ Y` (`hasSetMapping_of_pointing`): the size of `B` encodes the index
`k`.

`HasSetMapping.comap` transfers the property along an injection into a type that has it.
-/

open Set

namespace SetMapping

universe u

/-- The conclusion of `Erdos623.erdos_623.variants.lt_aleph_omega` for a type `X`: there is
`f : Finset X → X` with `f A ∉ A` for every finite `A`, such that every infinite `Y ⊆ X` contains a
finite `B` with `f B ∈ Y`. -/
def HasSetMapping (X : Type u) : Prop :=
  ∃ f : Finset X → X, (∀ A : Finset X, f A ∉ A) ∧
    ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y

/-- The `N` smallest elements of a finite set `B` (all of `B` if `#B ≤ N`). -/
def low {Z : Type u} [LinearOrder Z] (N : ℕ) (B : Finset Z) : Finset Z :=
  B.filter (fun y => (B.filter (· < y)).card < N)

/-- A pointing map on an infinite well-ordered type yields a set mapping without infinite
independent sets: `f B` is the element pointed to by the `N` smallest elements of `B` with index
`#B - N`. -/
theorem hasSetMapping_of_pointing {Z : Type u} [LinearOrder Z] [WellFoundedLT Z] [Infinite Z]
    {N : ℕ} {G : Finset Z → ℕ → Option Z} (hG : Pointing N G) : HasSetMapping Z := by
  classical
  have fb : ∀ B : Finset Z, ∃ z, z ∉ B := fun B => Infinite.exists_notMem_finset B
  choose fallback hfallback using fb
  let f : Finset Z → Z := fun B =>
    if h : ∃ c, G (low N B) (B.card - N) = some c ∧ c ∉ B then h.choose else fallback B
  refine ⟨f, fun B => ?_, fun Y hY => ?_⟩
  · simp only [f]
    split_ifs with h
    · exact h.choose_spec.2
    · exact hfallback B
  · set T : Set Z := {y | y ∈ Y ∧ (Y ∩ Ioi y).Infinite} with hT
    have hTinf : T.Infinite := by
      intro hfin
      have hD : (Y \ T).Infinite := hY.sdiff hfin
      obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min (Y \ T) hD.nonempty
      apply hm.2
      refine ⟨hm.1, ?_⟩
      apply (hD.sdiff (Set.finite_singleton m)).mono
      rintro z ⟨⟨hzY, hzT⟩, hzm⟩
      exact ⟨hzY, lt_of_le_of_ne (not_lt.1 (hmin z ⟨hzY, hzT⟩)) (Ne.symm hzm)⟩
    obtain ⟨S, hST, hS⟩ := hTinf.exists_subset_card_eq (N + 1)
    obtain ⟨x, hxS, k, hk⟩ := hG S hS
    have hSne : S.Nonempty := ⟨x, hxS⟩
    have hμT : S.max' hSne ∈ T := hST (Finset.mem_coe.2 (Finset.max'_mem S hSne))
    obtain ⟨C, hCU, hC⟩ := hμT.2.exists_subset_card_eq k
    have hAμ : ∀ a ∈ S.erase x, a ≤ S.max' hSne :=
      fun a ha => Finset.le_max' S a (Finset.mem_of_mem_erase ha)
    have hCμ : ∀ c ∈ C, S.max' hSne < c := fun c hc => (hCU (Finset.mem_coe.2 hc)).2
    have hdisj : Disjoint (S.erase x) C :=
      Finset.disjoint_left.2 fun a ha hc => absurd (hAμ a ha) (not_le.2 (hCμ a hc))
    have hAcard : (S.erase x).card = N := by
      rw [Finset.card_erase_of_mem hxS, hS, Nat.add_sub_cancel]
    have hBcard : (S.erase x ∪ C).card = N + k := by
      rw [Finset.card_union_of_disjoint hdisj, hAcard, hC]
    have hlow : low N (S.erase x ∪ C) = S.erase x := by
      ext y
      simp only [low, Finset.mem_filter]
      constructor
      · rintro ⟨hyB, hlt⟩
        rcases Finset.mem_union.1 hyB with hyA | hyC
        · exact hyA
        · exfalso
          apply absurd hlt
          rw [not_lt, ← hAcard]
          apply Finset.card_le_card
          intro a ha
          exact Finset.mem_filter.2
            ⟨Finset.mem_union_left _ ha, lt_of_le_of_lt (hAμ a ha) (hCμ y hyC)⟩
      · intro hyA
        refine ⟨Finset.mem_union_left _ hyA, ?_⟩
        rw [← hAcard]
        apply Finset.card_lt_card
        refine ⟨fun z hz => ?_, fun hsub => ?_⟩
        · obtain ⟨hzB, hzy⟩ := Finset.mem_filter.1 hz
          rcases Finset.mem_union.1 hzB with hzA | hzC
          · exact hzA
          · exact absurd (lt_trans hzy (lt_of_le_of_lt (hAμ y hyA) (hCμ z hzC))) (lt_irrefl _)
        · exact lt_irrefl y (Finset.mem_filter.1 (hsub hyA)).2
    have hxB : x ∉ S.erase x ∪ C := by
      intro hx
      rcases Finset.mem_union.1 hx with hxA | hxC
      · exact (Finset.mem_erase.1 hxA).1 rfl
      · exact absurd (Finset.le_max' S x hxS) (not_le.2 (hCμ x hxC))
    have hGx : G (low N (S.erase x ∪ C)) ((S.erase x ∪ C).card - N) = some x := by
      rw [hlow, hBcard, Nat.add_sub_cancel_left]
      apply hk
      intro y
      rw [Finset.mem_erase, and_comm]
    refine ⟨S.erase x ∪ C, fun z hz => ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hz) with hzA | hzC
      · exact (hST (Finset.mem_coe.2 (Finset.mem_of_mem_erase hzA))).1
      · exact (hCU (Finset.mem_coe.2 hzC)).1
    · have h : ∃ c, G (low N (S.erase x ∪ C)) ((S.erase x ∪ C).card - N) = some c ∧
          c ∉ S.erase x ∪ C := ⟨x, hGx, hxB⟩
      have hfx : f (S.erase x ∪ C) = x := by
        have hcx : h.choose = x := Option.some_injective _ (h.choose_spec.1.symm.trans hGx)
        simp only [f, h, ↓reduceDIte]
        exact hcx
      rw [hfx]
      exact (hST (Finset.mem_coe.2 hxS)).1

/-- The set-mapping property passes to an infinite type that injects into a type having it:
`g A` is the preimage of `f (i '' A)` when it exists, and an element outside `A` otherwise. -/
theorem HasSetMapping.comap {X Z : Type u} [Infinite X] (i : X ↪ Z) (h : HasSetMapping Z) :
    HasSetMapping X := by
  classical
  obtain ⟨f, hf, hY⟩ := h
  have fb : ∀ B : Finset X, ∃ x, x ∉ B := fun B => Infinite.exists_notMem_finset B
  choose fallback hfallback using fb
  refine ⟨fun A => (Function.partialInv i (f (A.map i))).getD (fallback A), fun A hA => ?_,
    fun Y hYinf => ?_⟩
  · cases hp : Function.partialInv i (f (A.map i)) with
    | none =>
      dsimp only at hA
      rw [hp] at hA
      exact hfallback A hA
    | some x =>
      dsimp only at hA
      rw [hp] at hA
      have hx : i x = f (A.map i) := (i.injective.isPartialInv x _).1 hp
      exact hf (A.map i) (hx ▸ Finset.mem_map_of_mem i hA)
  · obtain ⟨B', hB'Y, hfB'⟩ := hY (i '' Y) (hYinf.image i.injective.injOn)
    refine ⟨B'.preimage i i.injective.injOn, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hB'Y (Finset.mem_preimage.1 (Finset.mem_coe.1 hx))
      exact i.injective hyx ▸ hy
    · have hBmap : (B'.preimage i i.injective.injOn).map i = B' := by
        ext z
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hz
          obtain ⟨x, -, rfl⟩ := hB'Y (Finset.mem_coe.2 hz)
          exact ⟨x, hz, rfl⟩
      obtain ⟨y, hy, hyf⟩ := hfB'
      simp only [hBmap, ← hyf, Function.partialInv_left i.injective, Option.getD_some]
      exact hy

end SetMapping
