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
public import Erdos623ErdosHajnal.Encoding
public import Erdos623ErdosHajnal.Main

/-!
# Erdős Problem 623: the Erdős–Hajnal set-mapping theorem below `ℵ_ω`

* `Erdos623ErdosHajnal.Pointing`: maps `G : Finset X → ℕ → Option X` pointing into all
  `(n + 1)`-element subsets, and the indexed Kuratowski lemma `SetMapping.exists_pointing` for
  types of cardinality at most `ℵ_n`.
* `Erdos623ErdosHajnal.Encoding`: the set-mapping property `SetMapping.HasSetMapping`, obtained
  from a pointing map on an infinite well-ordered type by encoding the index in the size of a
  finite set (`SetMapping.hasSetMapping_of_pointing`), and its transfer along injections.
* `Erdos623ErdosHajnal.Main`: the theorem `SetMapping.lt_aleph_omega` for `ℵ₀ ≤ #X < ℵ_ω`.
-/
