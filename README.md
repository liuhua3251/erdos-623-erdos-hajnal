# Erdős Problem 623 in Lean 4: the Erdős–Hajnal set-mapping theorem below ℵ_ω

A complete Lean 4 / Mathlib formalization, with no `sorry` and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`, of the solved variant of
[Erdős Problem 623](https://www.erdosproblems.com/623): **if `ℵ₀ ≤ |X| < ℵ_ω`, there is a map
`f` from the finite subsets of `X` to `X` with `f(A) ∉ A` for every finite `A` and no infinite
independent set** (Erdős and Hajnal, 1958). It is prepared for the
[Palomar Registry](https://palomar-registry.org/).

## Statement

A set `Y ⊆ X` is *independent* for `f` if `f(B) ∉ Y` for every finite `B ⊆ Y`. Erdős Problem 623
asks whether every such `f` on a set of cardinality `ℵ_ω` has an infinite independent set; Erdős
and Hajnal showed that below `ℵ_ω` the answer is no.

| Lean declaration (in `Challenge.lean`) | Statement |
| --- | --- |
| `Erdos623.erdos_623.variants.lt_aleph_omega` | `∀ X : Type u, ℵ₀ ≤ #X → #X < ℵ_ ω → ∃ f : Finset X → X, (∀ A, f A ∉ A) ∧ ∀ Y : Set X, Y.Infinite → ∃ B : Finset X, ↑B ⊆ Y ∧ f B ∈ Y` |

The statement is copied verbatim, in name and type, from `FormalConjectures/ErdosProblems/623.lean`
of [google-deepmind/formal-conjectures pull request #8764](https://github.com/google-deepmind/formal-conjectures/pull/8764)
(commit `4e7e08dd`), where it is recorded as `research solved` with `sorry`. The main problem, the
case `|X| = ℵ_ω`, is independent of ZFC if a measurable cardinal is consistent (Lee 2026, Koepke
1984) and is not addressed here.

## Proof outline

**1. Pointing maps** (`Erdos623ErdosHajnal/Pointing.lean`). A map `G : Finset X → ℕ → Option X`
*points into* every `(n + 1)`-element set if each such set `S` contains an `x` with
`G (S \ {x}) k = some x` for some index `k` (`SetMapping.Pointing n G`).

* A countable `X` has one for `n = 0`: `G A k` is the element with index `k` in an injective
  enumeration of `X`.
* Successor step (`SetMapping.exists_pointing_succ`): if every proper initial segment `Iio β` of a
  linear order has such a map `G_β` for `n`, then `G A k := G_β (A \ {β}) k` with `β = max A` works
  for `n + 1`. For `|S| = n + 2` and `β = max S`, the set `S \ {β}` lies in `Iio β`, and removing
  the pointed element `x < β` does not change the maximum.
* `SetMapping.exists_pointing`: by induction on `n`, every type of cardinality at most `ℵ_n` has
  a map pointing into its `(n + 1)`-element sets. The step uses the well-order
  `(ℵ_ (n + 1)).ord.ToType` of type `ω_(n+1)`, whose proper initial segments have cardinality at
  most `ℵ_n` (`Cardinal.mk_Iio_lt`), and pulls the map back along an injection.

This is an indexed form of Kuratowski's free-set construction (1951): the natural-number index
replaces the finite set of values in Kuratowski's theorem.

**2. Encoding the index in the size of a set** (`Erdos623ErdosHajnal/Encoding.lean`). Let `X` be
infinite and well-ordered, with `G` pointing into its `(N + 1)`-element sets. For finite `B`, let
`low N B` be the `N` smallest elements of `B` and put `f B := x` if
`G (low N B) (#B - N) = some x` with `x ∉ B`, and otherwise any element outside `B`. Given an
infinite `Y ⊆ X`:

1. The elements of `Y` that have infinitely many elements of `Y` above them form an infinite set,
   because in a well-order the least element of an infinite set has all the others above it.
2. Choose `N + 1` of them as `S`, and let `x ∈ S` and `k` be given by `G`.
3. Take `B = (S \ {x}) ∪ C`, where `C` consists of `k` elements of `Y` above `max S`. Then
   `low N B = S \ {x}` and `#B - N = k`, so `f B = x ∈ Y` (`SetMapping.hasSetMapping_of_pointing`).

**3. The theorem** (`Erdos623ErdosHajnal/Main.lean`, `SetMapping.lt_aleph_omega`). Since `ℵ_ω`
is the supremum of the `ℵ_n`, `#X < ℵ_ω` gives `#X ≤ ℵ_n` for some `n`. Apply steps 1 and 2 to
`(ℵ_ n).ord.ToType` and transfer the map to `X` along an injection
(`SetMapping.HasSetMapping.comap`).

The proof is pure cardinal arithmetic. It involves no finite enumeration, `decide` or
`native_decide`.

## Layout

| File | Lines | Content |
| --- | ---: | --- |
| `Challenge.lean` | 61 | the statement of record (audit this file) |
| `Solution.lean` | 56 | the same theorem, proved from the library |
| `Erdos623ErdosHajnal/Pointing.lean` | 156 | pointing maps and the indexed Kuratowski lemma |
| `Erdos623ErdosHajnal/Encoding.lean` | 183 | the size encoding and the transfer along injections |
| `Erdos623ErdosHajnal/Main.lean` | 60 | `ℵ_ω` as a supremum, and the main theorem |
| `comparator.json` | | the declaration and axioms that Comparator checks |
| `formalization.yaml` | | Palomar metadata (sources, scope, automation, review) |

## Verification

All checks were run locally on Lean / Mathlib `v4.36.0`:

- `palomar-kit check --full --no-sandbox` passes 11/11. This covers the static checks, a serial
  `lake build --wfail` of all 6 modules, `pp.all` identity of the theorem type between `Challenge`
  and `Solution`, an axiom audit (only `propext`, `Classical.choice` and `Quot.sound`), and
  `lake comparator`, accepted by the Lean, NanoDa and con-ron kernels. CI runs the comparator in a
  bubblewrap sandbox.
- On an Apple Silicon Mac with 8 GB of memory, one `lake comparator` run took 33–37 s whichever
  external kernel was added (peak memory about 1.6 GB).
- **`type_of%` transfer to formal-conjectures.** The library was recompiled inside
  formal-conjectures (Lean / Mathlib `v4.33.1`) against the exact statement of pull request #8764
  (commit `4e7e08dd`). The transfer holds with `[propext, Classical.choice, Quot.sound]`:

  ```lean
  theorem transfer_1 : type_of% @Erdos623.erdos_623.variants.lt_aleph_omega :=
    @SetMapping.lt_aleph_omega
  ```

  The library only uses Mathlib names that exist in both versions, such as `Set.Infinite.sdiff`,
  `Function.Injective.isPartialInv` and `Cardinal.mk_Iio_lt`.

## Check locally

```bash
palomar-kit check --full
```

Or, with Lake only (one Lean process at a time on small machines):

```bash
lake build --wfail
```

## Submit

Push, wait for the `CI` and `Palomar preflight` workflows to pass, then submit at
<https://submit.palomar-registry.org/>.

## Prior work

A prior-work search (Palomar Registry, formal-conjectures pull requests and issues, aggregators and
GitHub code search) found no earlier formal proof of this statement:

- The [lean-genius](https://github.com/rjwalters/lean-genius) aggregator states the Erdős–Hajnal
  theorem below `ℵ_ω` as an `axiom` (`erdos_hajnal_below_aleph_omega`) and does not prove it.
- S. Lee's [Lean development](https://github.com/lsngchl/Erdos623) formalizes the equivalence of a
  positive answer to Erdős Problem 623 with Koepke's free-subset property. It does not address
  this statement.
- A closed formal-conjectures pull request (#2942) added a differently worded statement with
  `sorry` only.

See `related_formalizations` in `formalization.yaml`.

## AI assistance

This formalization was written with Claude Code (model `claude-opus-5-5`) acting as a coding agent
under the direction of the maintainer. The workflow is described in `formalization.yaml`
(`automation`).

## Licence

Apache-2.0. `Challenge.lean` and `Solution.lean` contain a statement from
google-deepmind/formal-conjectures (Apache-2.0).

## 中文简介

本仓库在 Lean 4 / Mathlib（v4.36.0）中完整证明了 Erdős 第 623 题的已解决变体 `erdos_623.variants.lt_aleph_omega`（Erdős–Hajnal 1958），不含 `sorry`，只用三条标准公理：

> 若集合 X 满足 ℵ₀ ≤ |X| < ℵ_ω，则存在映射 f：X 的有限子集 → X，使得对每个有限集 A 都有 f(A) ∉ A，并且 X 没有无穷独立集，即每个无穷子集 Y 都含有某个有限子集 B，使 f(B) ∈ Y。

命题逐字照搬 formal-conjectures PR #8764 中的 `623.lean`。主问题（|X| = ℵ_ω 的情形）在可测基数相容的前提下独立于 ZFC（Lee 2026，Koepke 1984），本仓库不涉及。

证明分三步，全程只做基数论证，没有任何有限枚举，也没有用 `decide` 或 `native_decide`：

1. **带编号的 Kuratowski 引理**（`Pointing.lean`）：基数 ≤ ℵ_n 的集合上存在映射 G(有限集, 编号) ↦ 元素，使得每个 n+1 元集 S 中都有某个 x 满足 G(S∖{x}, k) = x。对 n 归纳：可数情形取单射枚举；后继步把集合良序成 ω_(n+1) 型，每个真初始段的基数都不超过 ℵ_n，再取有限集的最大元，把问题交给该最大元以下的初始段。
2. **用集合大小编码编号**（`Encoding.lean`）：对有限集 B，若 G(B 中最小的 n 个元素, |B| − n) 返回某个不在 B 中的元素 x，则令 f(B) = x，否则在 B 外任取一个元素作为 f(B)（从而对所有有限集 B 都有 f(B) ∉ B）。对任一无穷集 Y，先取 n+1 个"上方还有无穷多个 Y 中元素"的点组成 S，由 G 得到 x ∈ S 和 k，再在 max S 上方补 k 个 Y 中元素组成 C，令 B = (S∖{x}) ∪ C，则 x ∉ B 且 B 中最小的 n 个元素恰为 S∖{x}、|B| − n = k，故 f(B) = x ∈ Y。
3. **主定理**（`Main.lean`）：ℵ_ω 是各 ℵ_n 的上确界，所以 |X| ≤ ℵ_n 对某个 n 成立；在 (ℵ_n).ord.ToType 上构造好映射后，沿单射搬到 X 上。

本地 `palomar-kit check --full --no-sandbox` 11/11 全部通过，包括串行 `--wfail` 编译、Challenge 与 Solution 的 pp.all 逐字比对、公理审计，以及 Lean、NanoDa、con-ron 三个内核的 `lake comparator`（单次 33–37 秒）。在 formal-conjectures（v4.33.1）里做的 `type_of%` 跨版本验证也通过。
