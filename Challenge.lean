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

public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

/-!
# Erdős Problem 623: the Erdős–Hajnal theorem below ℵ_ω (statement)

[Erdős Problem 623](https://www.erdosproblems.com/623) asks: if $X$ has cardinality
$\aleph_\omega$ and $f$ maps the finite subsets of $X$ to $X$ with $f(A) \notin A$ for all $A$,
must there be an infinite $Y \subseteq X$ that is *independent*, that is, $f(B) \notin Y$ for every
finite $B \subseteq Y$? Erdős and Hajnal [ErHa58] showed that the answer is no for every infinite $X$ of cardinality below
$\aleph_\omega$ (whereas $|X| = \aleph_\omega$ is independent of ZFC if a measurable cardinal is
consistent). That result is recorded in `google-deepmind/formal-conjectures` as the `research solved`
variant `Erdos623.erdos_623.variants.lt_aleph_omega` and is stated here.

The statement below is copied verbatim, in name and in type, from
`FormalConjectures/ErdosProblems/623.lean` of `google-deepmind/formal-conjectures` (pull request
#8764, commit `4e7e08dd`). The upstream file also opens the namespaces `Filter`, `Real` and `Set`,
which the statement does not use.

*References:*
- [erdosproblems.com/623](https://www.erdosproblems.com/623)
- [ErHa58] Erdős, P. and Hajnal, A., *On the structure of set mappings*. Acta Math. Acad. Sci.
  Hungar. (1958), 111-133.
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
      ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y := by
  sorry

end Erdos623
