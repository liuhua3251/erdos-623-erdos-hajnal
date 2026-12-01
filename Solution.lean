/-
Copyright 2025 The Formal Conjectures Authors.
Modifications Copyright 2026 liuhua.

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

public import Erdos623ErdosHajnal

@[expose] public section

/-!
# Erdős Problem 623: the Erdős–Hajnal theorem below ℵ_ω (solution)

This module restates the theorem of `Challenge.lean` verbatim and proves it with
`SetMapping.lt_aleph_omega` from the library `Erdos623ErdosHajnal`
(`Erdos623ErdosHajnal/Main.lean`), whose statement is identical. The proof:

* `SetMapping.exists_pointing` (`Erdos623ErdosHajnal/Pointing.lean`): a type of cardinality at most
  $\aleph_n$ has a map $G$ from finite sets and indices to elements such that every
  $(n+1)$-element set $S$ contains an $x$ with $G(S \setminus \{x\}, k) = x$ for some $k$
  (induction on $n$, taking the maximum in a well-order of type $\omega_{n+1}$);
* `SetMapping.hasSetMapping_of_pointing` (`Erdos623ErdosHajnal/Encoding.lean`): on an infinite
  well-ordered type, $f(B) := G(\text{the } n \text{ smallest elements of } B, |B| - n)$ has no
  infinite independent set, because the extra elements of $B$ can be taken from $Y$ above the
  pointing set and their number encodes the index $k$.
-/

open scoped Cardinal Ordinal

namespace Erdos623

universe u

/--
Erdős and Hajnal [ErHa58] proved that the answer is no if $|X| < \aleph_\omega$: there is an
$f$ with $f(A) \notin A$ for all finite $A$ and no infinite independent set. We require $X$ to be
infinite, since for finite $X$ no such $f$ exists (take $A = X$).
-/
theorem erdos_623.variants.lt_aleph_omega (X : Type u) (hX₀ : ℵ₀ ≤ #X) (hX : #X < ℵ_ ω) :
    ∃ f : Finset X → X, (∀ A : Finset X, f A ∉ A) ∧
      ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y :=
  SetMapping.lt_aleph_omega X hX₀ hX

end Erdos623
