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

public import Erdos623ErdosHajnal.Encoding

@[expose] public section

/-!
# The Erdős–Hajnal theorem below `ℵ_ω`

If `ℵ₀ ≤ #X < ℵ_ω`, then `#X ≤ ℵ_n` for some natural number `n` (`ℵ_ω` is the supremum of the
`ℵ_n`). The type `(ℵ_ n).ord.ToType` is infinite, well-ordered and of cardinality `ℵ_n`, so it has
a map pointing into its `(n + 1)`-element subsets (`SetMapping.exists_pointing`) and hence a set
mapping without infinite independent sets (`SetMapping.hasSetMapping_of_pointing`); this transfers
to `X` along an injection (`SetMapping.HasSetMapping.comap`).
-/

open Cardinal
open scoped Cardinal Ordinal

namespace SetMapping

universe u

/-- A cardinal below `ℵ_ω` is at most `ℵ_n` for some natural number `n`. -/
theorem exists_nat_le_aleph {c : Cardinal.{u}} (hc : c < ℵ_ ω) : ∃ n : ℕ, c ≤ ℵ_ n := by
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at hc
  obtain ⟨⟨o, ho⟩, hlt⟩ := (lt_ciSup_iff' bddAbove_of_small).1 hc
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho
  exact ⟨n, hlt.le⟩

/-- **Erdős–Hajnal (1958).** If `ℵ₀ ≤ #X < ℵ_ω`, there is `f : Finset X → X` with `f A ∉ A` for
every finite `A` such that every infinite `Y ⊆ X` contains a finite `B` with `f B ∈ Y`; that is,
`f` has no infinite independent set. -/
theorem lt_aleph_omega (X : Type u) (hX₀ : ℵ₀ ≤ #X) (hX : #X < ℵ_ ω) :
    ∃ f : Finset X → X, (∀ A : Finset X, f A ∉ A) ∧
      ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y := by
  obtain ⟨n, hn⟩ := exists_nat_le_aleph hX
  have : Infinite X := Cardinal.infinite_iff.2 hX₀
  have : Infinite (ℵ_ (n : Ordinal)).ord.ToType :=
    Cardinal.infinite_iff.2 (by rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph0_le_aleph _)
  obtain ⟨G, hG⟩ := exists_pointing n (ℵ_ (n : Ordinal)).ord.ToType (Cardinal.mk_ord_toType _).le
  obtain ⟨i⟩ := (Cardinal.le_def X _).1 (hn.trans_eq (Cardinal.mk_ord_toType _).symm)
  exact (hasSetMapping_of_pointing hG).comap i

end SetMapping
