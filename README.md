> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-580-lean

Standalone zero-Mathlib Lean 4.37.1 formalization proving the unconditional minimum-degree core lemma, greedy rooted tree embedding, sharp star embedding, and the exact `1/4`-of-`k` (`1/8`-of-`n` for Loebl) tree-containment bounds for Erdos Problem #580 (Loebl's `n/2-n/2-n/2` conjecture / Komlos-Sos conjecture).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #580 (`google-deepmind/formal-conjectures`, `ErdosProblems/580.lean`) asks whether every graph on `n` vertices with at least `n/2` vertices of degree at least `n/2` contains every tree on at most `n/2` vertices (Loebl's conjecture), and more generally whether at least `n/2` vertices of degree at least `k` forces every tree on `k` vertices (Komlos-Sos conjecture).

The full conjecture for all `n` (and the Komlos-Sos generalization) remains open in `formal-conjectures` with zero prior formal proofs. This repository proves unconditionally in standalone Lean 4.37.1 (`import Init` only, zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`, standard axioms only):

- `Erdos580.erdos580_star_embed`: sharp star containment for Komlos-Sos. If some vertex `v < n` has `deg(v) >= k`, then for every `1 <= m <= k + 1`, there is a center `v < n` and a duplicate-free list of `m - 1` neighbors of `v`.
- `Erdos580.erdos580_exists_min_deg_subgraph`: unconditional minimum-degree core lemma. If `G` is a simple graph on `n >= 1` vertices with at least `n/2` vertices of degree `>= k` and `4 * (d - 1) < k` (`1 <= d`), then `G` contains a nonempty duplicate-free induced subgraph `K` with minimum degree `>= d`.
- `Erdos580.erdos580_tree_embed_of_min_deg`: universal greedy rooted tree embedding. Every nonempty finite subgraph `K` with minimum induced degree `>= d` contains an injective graph-homomorphic copy of every rooted tree `T` of size `<= d + 1`, rooted at any chosen vertex `r` in `K`.
- `Erdos580.erdos580_komlos_sos_quarter`: for all `n >= 1`, all simple graphs `G` on `n` vertices, all `k`, and all rooted trees `T` with `2 <= T.size` and `4 * (T.size - 2) < k`, if at least `n/2` vertices have degree `>= k`, then `T` embeds injectively into `G`.
- `Erdos580.erdos580_loebl_one_eighth`: exact Loebl specialization. For all `n >= 1`, all simple graphs `G` on `n` vertices, and all rooted trees `T` with `2 <= T.size` and `8 * (T.size - 2) < n`, if at least `n/2` vertices satisfy `n <= 2 * deg(v)`, then `T` embeds injectively into `G`.

## Proof Outline

1. From `n <= 2 * |{v | deg(v) >= k}|`, the degree sum satisfies `n * k <= 2 * sumDegIn G (verts G)`. When `4 * (d - 1) < k`, this strictly exceeds `2 * (d - 1) * n`.
2. Iteratively deleting any vertex of induced degree `< d` drops the internal degree sum by `2 * deg_H(u) <= 2 * (d - 1)`, preserving the strict inequality `2 * (d - 1) * |H| < sumDegIn G H`. By strong induction on `|H|`, the process terminates at a nonempty induced subgraph `K` with minimum degree `>= d`.
3. Any rooted tree `T` with `T.size <= d + 1` embeds greedily into `K`: when placing a child subtree rooted at a fresh neighbor of `p` (`p in used`), removing `p` from `used` (valid since `G` is loopless) leaves strictly fewer than `d` forbidden vertices, so a fresh neighbor in `K` always exists.

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos580.lean
lean -DautoImplicit=false Erdos580Sharp.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output (all 5/5 theorems):

- `Erdos580.erdos580_star_embed`: `[propext, Classical.choice, Quot.sound]`
- `Erdos580.erdos580_exists_min_deg_subgraph`: `[propext, Classical.choice, Quot.sound]`
- `Erdos580.erdos580_tree_embed_of_min_deg`: `[propext, Classical.choice, Quot.sound]`
- `Erdos580.erdos580_komlos_sos_quarter`: `[propext, Classical.choice, Quot.sound]`
- `Erdos580.erdos580_loebl_one_eighth`: `[propext, Classical.choice, Quot.sound]`

No `sorry`, no `native_decide`, no custom axioms, no Mathlib, and no warnings.

## Additional File: `Erdos580Sharp.lean`

Sharp degeneracy-peeling upgrade improving `4 * (d - 1) < k` (`1/4` Komlos-Sos, `1/8` Loebl) to `3 * (d - 1) <= k` (`1/3` Komlos-Sos, `1/6` Loebl), which is asymptotically sharp for minimum-degree cores (`5/5` theorems strictly `[propext, Classical.choice, Quot.sound]`, `import Init` only, zero Mathlib, zero `Std` imports):

- `Erdos580Sharp.erdos580_degen_big_deg_bound`: for any nonempty `(d - 1)`-degenerate `H` (`1 <= d`), `sumBigDegIn G isBig H <= (H.length + (H.filter isBig).length - 1) * (d - 1)`.
- `Erdos580Sharp.erdos580_exists_min_deg_subgraph_third`: for `2 <= d`, `1 <= n`, `n <= 2 * |Big|`, and `3 * (d - 1) <= k`, `G` contains a nonempty induced subgraph `K` with minimum degree `>= d`.
- `Erdos580Sharp.erdos580_komlos_sos_third`: for all `n >= 1`, all simple graphs `G`, all `k`, and all rooted trees `T` with `3 <= T.size` and `3 * (T.size - 2) <= k`, `T` embeds injectively into `G`.
- `Erdos580Sharp.erdos580_loebl_one_sixth`: exact Loebl specialization (`6 * (T.size - 2) <= n` for `3 <= T.size`).
- `Erdos580Sharp.erdos580_third_near_tight_example`: explicit `combedP4` witness (`n = 8`, `|Big| = 4`, `sumBigDeg = 10 = (3 * 4 - 2) * 1`).

## License

MIT. See [LICENSE](LICENSE).
