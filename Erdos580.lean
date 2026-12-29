/-
Erdos Problem #580 (Loebl's n/2-n/2-n/2 conjecture / Komlos-Sos conjecture):
Standalone zero-Mathlib Lean 4.37.1 proof of the unconditional minimum-degree
core theorem, greedy tree embedding, sharp star embedding, and the exact
1/4-of-k (1/8-of-n for Loebl) tree-containment bound for ALL n, k, and ALL
rooted trees.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos580_star_embed`:
   Sharp star containment for Komlos-Sos: if some vertex v < n has deg(v) >= k,
   then for every m <= k + 1 there is a center v < n and a Nodup list of m - 1
   neighbors of v in G.

2. `erdos580_exists_min_deg_subgraph`:
   If G is a simple graph on n >= 1 vertices with n <= 2 * |{v < n | deg(v) >= k}|
   and 4 * (d - 1) < k (with 1 <= d), then there exists a nonempty Nodup subset
   H of vertices in [0, n) such that every v in H has deg_H(v) >= d.

3. `erdos580_tree_embed_of_min_deg`:
   Every nonempty finite simple subgraph H with minimum degree >= d contains
   an injective graph-homomorphic copy of every rooted tree T with size(T) <= d + 1,
   rooted at any chosen vertex r in H.

4. `erdos580_komlos_sos_quarter`:
   For ALL n >= 1, ALL simple graphs G on n vertices, ALL k, and ALL rooted trees T
   with 2 <= T.size and 4 * (T.size - 2) < k:
   if n <= 2 * |{v < n | deg(v) >= k}|, then T embeds injectively into G.

5. `erdos580_loebl_one_eighth`:
   Exact specialization to Loebl's n/2-n/2-n/2 hypothesis:
   for ALL n >= 1, ALL simple graphs G on n vertices, and ALL rooted trees T
   with 2 <= T.size and 8 * (T.size - 2) < n:
   if n <= 2 * |{v < n | n <= 2 * deg(v)}|, then T embeds injectively into G.

Author: @staccoverflow
-/

import Init

namespace Erdos580

/-- A finite simple graph on vertices `0, 1, ..., n - 1`. -/
structure SimpleGraphN where
  n : Nat
  adj : Nat → Nat → Bool
  symm : ∀ u v : Nat, adj u v = adj v u
  loopless : ∀ u : Nat, adj u u = false

/-- Neighbors of `u` inside a vertex list `H`. -/
def nbrsIn (G : SimpleGraphN) (H : List Nat) (u : Nat) : List Nat :=
  H.filter (fun v => G.adj u v)

/-- Degree of `u` inside a vertex list `H`. -/
def degIn (G : SimpleGraphN) (H : List Nat) (u : Nat) : Nat :=
  (nbrsIn G H u).length

/-- Sum of induced degrees over a vertex list `H`. -/
def sumDegIn (G : SimpleGraphN) (H : List Nat) : Nat :=
  H.foldr (fun u acc => degIn G H u + acc) 0

/-- Full vertex list `[0, 1, ..., G.n - 1]`. -/
def verts (G : SimpleGraphN) : List Nat :=
  List.range G.n

/-- Full degree of `u` in `G`. -/
def deg (G : SimpleGraphN) (u : Nat) : Nat :=
  degIn G (verts G) u

/-- Rooted finite tree. -/
inductive RTree : Type where
  | node : List RTree → RTree

mutual
/-- Number of vertices in a rooted tree. -/
def RTree.size : RTree → Nat
  | .node cs => 1 + forestSize cs
/-- Number of vertices in a forest. -/
def forestSize : List RTree → Nat
  | [] => 0
  | t :: ts => t.size + forestSize ts
end

theorem RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [RTree.size]

mutual
/-- An injective embedding of a rooted tree `T` into `G` returning the list of
all placed vertices (with root `r` as the head) and witnessing every edge. -/
inductive EmbedsIn (G : SimpleGraphN) : RTree → Nat → List Nat → Prop where
  | mk {cs : List RTree} {r : Nat} {childrenVerts : List Nat}
      (hr_mem : r < G.n)
      (hsub : ∀ v ∈ childrenVerts, v < G.n)
      (hnd : (r :: childrenVerts).Nodup)
      (hcs : EmbedsForestIn G r cs childrenVerts) :
      EmbedsIn G (.node cs) r (r :: childrenVerts)

/-- Embedding of a forest whose tree roots are all adjacent to parent `p`. -/
inductive EmbedsForestIn (G : SimpleGraphN) : Nat → List RTree → List Nat → Prop where
  | nil {p : Nat} : EmbedsForestIn G p [] []
  | cons {p : Nat} {t : RTree} {ts : List RTree} {r : Nat} {vt vts : List Nat}
      (hadj : G.adj p r = true)
      (ht : EmbedsIn G t r vt)
      (hts : EmbedsForestIn G p ts vts)
      (hdisj : ∀ x ∈ vt, x ∉ vts) :
      EmbedsForestIn G p (t :: ts) (vt ++ vts)
end

/-- Helper: filtering preserves `Nodup`. -/
theorem nodup_filter {α : Type} {p : α → Bool} {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
      simp only [List.filter_cons]
      cases hp : p x
      · exact ih hxs
      · refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
        intro hx
        exact hnot (List.mem_filter.mp hx).1

/-- Helper: `filter` length with a predicate on `cons`. -/
theorem degIn_cons (G : SimpleGraphN) (u : Nat) (H : List Nat) (v : Nat) :
    degIn G (u :: H) v = (if G.adj v u then 1 else 0) + degIn G H v := by
  dsimp only [degIn, nbrsIn]
  simp only [List.filter_cons]
  cases G.adj v u <;> simp <;> omega

/-- Helper: `sumDegIn` is invariant under list permutation of `H`? Better:
directly compute `sumDegIn` after removing an element from the front or back! -/
theorem foldr_add_split (f : Nat → Nat) (g : Nat → Nat) (L : List Nat) :
    L.foldr (fun x acc => (f x + g x) + acc) 0 =
    L.foldr (fun x acc => f x + acc) 0 + L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      omega

theorem foldr_ite_adj_eq_degIn (G : SimpleGraphN) (u : Nat) (H : List Nat) :
    H.foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 = degIn G H u := by
  induction H with
  | nil => simp [degIn, nbrsIn]
  | cons x xs ih =>
      simp only [List.foldr_cons, ih, degIn, nbrsIn, List.filter_cons]
      rw [G.symm x u]
      cases G.adj u x <;> simp <;> omega

/-- Adding a new vertex `u` increases `sumDegIn` by `2 * degIn G H u`. -/
theorem sumDegIn_cons (G : SimpleGraphN) (u : Nat) (H : List Nat) :
    sumDegIn G (u :: H) = 2 * degIn G H u + sumDegIn G H := by
  dsimp only [sumDegIn]
  simp only [List.foldr_cons]
  have hu : degIn G (u :: H) u = degIn G H u := by
    rw [degIn_cons, G.loopless u]
    simp
  have hrest :
      H.foldr (fun v acc => degIn G (u :: H) v + acc) 0 =
      degIn G H u + H.foldr (fun v acc => degIn G H v + acc) 0 := by
    have hfun : (fun v acc => degIn G (u :: H) v + acc) =
        (fun v acc => ((if G.adj v u then 1 else 0) + degIn G H v) + acc) := by
      funext v acc; rw [degIn_cons]
    rw [hfun, foldr_add_split, foldr_ite_adj_eq_degIn]
  rw [hu, hrest]
  omega

/-- Erasing a vertex `u` that occurs in a `Nodup` list `H` preserves `sumDegIn` up to `2 * degIn`. -/
theorem degIn_erase_eq_of_mem_nodup (G : SimpleGraphN) {H : List Nat} {u v : Nat}
    (hnd : H.Nodup) (hu : u ∈ H) (huv : u ≠ v) :
    degIn G (H.filter (fun w => decide (w ≠ u))) v =
      degIn G H v - (if G.adj v u then 1 else 0) := by
  induction H with
  | nil => simp at hu
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hx : x = u
      · subst hx
        have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
          apply List.filter_eq_self.mpr
          intro w hw
          simp [show w ≠ x from fun h => hnot (h ▸ hw)]
        simp only [List.filter_cons, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ite_false, hkeep]
        rw [degIn_cons]
        cases G.adj v x <;> simp
      · have hdec : decide (x ≠ u) = true := by simp [hx]
        have hu_xs : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hx rfl)
          · exact h
        have hpos_if : G.adj v u = true → 1 ≤ degIn G xs v := by
          intro hadj
          dsimp only [degIn, nbrsIn]
          have hmem : u ∈ xs.filter (fun w => G.adj v w) := List.mem_filter.mpr ⟨hu_xs, hadj⟩
          cases hf : xs.filter (fun w => G.adj v w) with
          | nil => rw [hf] at hmem; simp at hmem
          | cons _ _ => simp
        simp only [List.filter_cons, hdec, ite_true]
        rw [degIn_cons, degIn_cons, ih hxs hu_xs]
        cases h1 : G.adj v x <;> cases h2 : G.adj v u
        · simp
        · have := hpos_if h2; simp
        · simp
        · have := hpos_if h2; simp; omega

theorem degIn_eq_degIn_filter_ne (G : SimpleGraphN) {H : List Nat} {u : Nat} (hnd : H.Nodup) :
    degIn G (H.filter (fun w => decide (w ≠ u))) u = degIn G H u := by
  induction H with
  | nil => simp [degIn, nbrsIn]
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hx : x = u
      · subst hx
        have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
          apply List.filter_eq_self.mpr
          intro w hw
          simp [show w ≠ x from fun h => hnot (h ▸ hw)]
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false, hkeep]
        rw [degIn_cons, G.loopless x]
        simp
      · have hdec : decide (x ≠ u) = true := by simp [hx]
        simp only [List.filter_cons, hdec, ite_true]
        rw [degIn_cons, degIn_cons, ih hxs]

/-- Removing `u` from a `Nodup` list `H` decreases `sumDegIn` by `2 * degIn G H u`. -/
theorem sumDegIn_filter_ne (G : SimpleGraphN) {H : List Nat} {u : Nat}
    (hnd : H.Nodup) (hu : u ∈ H) :
    sumDegIn G (H.filter (fun w => decide (w ≠ u))) + 2 * degIn G H u = sumDegIn G H := by
  induction H with
  | nil => simp at hu
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hx : x = u
      · subst hx
        have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
          apply List.filter_eq_self.mpr
          intro w hw
          simp [show w ≠ x from fun h => hnot (h ▸ hw)]
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ite_false, hkeep]
        rw [sumDegIn_cons, degIn_cons, G.loopless x]
        simp
        omega
      · have hdec : decide (x ≠ u) = true := by simp [hx]
        have hu_xs : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hx rfl)
          · exact h
        simp only [List.filter_cons, hdec, ite_true]
        rw [sumDegIn_cons, sumDegIn_cons]
        have hdegx : degIn G (xs.filter (fun w => decide (w ≠ u))) x =
            degIn G xs x - (if G.adj x u then 1 else 0) :=
          degIn_erase_eq_of_mem_nodup G hxs hu_xs (Ne.symm hx)
        have hdegu : degIn G (x :: xs) u = (if G.adj u x then 1 else 0) + degIn G xs u :=
          degIn_cons G x xs u
        have hih := ih hxs hu_xs
        rw [hdegx, hdegu, G.symm u x]
        have hpos_if : G.adj x u = true → 1 ≤ degIn G xs x := by
          intro hadj
          dsimp only [degIn, nbrsIn]
          have hmem : u ∈ xs.filter (fun v => G.adj x v) := List.mem_filter.mpr ⟨hu_xs, hadj⟩
          cases hf : xs.filter (fun v => G.adj x v) with
          | nil => rw [hf] at hmem; simp at hmem
          | cons _ _ => simp
        cases hadj : G.adj x u with
        | false =>
            simp only [hadj, Bool.false_eq_true, ite_false, Nat.sub_zero, Nat.zero_add] at hdegx hdegu ⊢
            omega
        | true =>
            have h1 : 1 ≤ degIn G xs x := hpos_if hadj
            simp only [hadj, ite_true] at hdegx hdegu ⊢
            omega

/-- Lower bound on `sumDegIn` from having many vertices of degree `>= k`. -/
theorem sumDegIn_ge_filter_mul (G : SimpleGraphN) (H : List Nat) (k : Nat) :
    (H.filter (fun u => decide (k ≤ degIn G H u))).length * k ≤ sumDegIn G H := by
  have aux : ∀ K : List Nat,
      (K.filter (fun u => decide (k ≤ degIn G H u))).length * k ≤
      K.foldr (fun u acc => degIn G H u + acc) 0 := by
    intro K
    induction K with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.foldr_cons]
        by_cases hx : k ≤ degIn G H x
        · simp only [show decide (k ≤ degIn G H x) = true by simp [hx], ite_true,
            List.length_cons]
          have : (xs.filter (fun u => decide (k ≤ degIn G H u))).length * k + k =
              ((xs.filter (fun u => decide (k ≤ degIn G H u))).length + 1) * k := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · simp only [show decide (k ≤ degIn G H x) = false by simp [hx],
            Bool.false_eq_true, ite_false]
          omega
  exact aux H

/-- Theorem 1 (sharp star embedding for Komlos-Sos):
If some vertex `v < G.n` has `deg G v >= k`, then for every `m <= k + 1` with `1 <= m`,
there is a center `v < G.n` and a `Nodup` list of `m - 1` neighbors of `v` in `G`. -/
theorem erdos580_star_embed (G : SimpleGraphN) (k m : Nat) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    (hex : ∃ v : Nat, v < G.n ∧ k ≤ deg G v) :
    ∃ (v : Nat) (leaves : List Nat),
      v < G.n ∧ leaves.Nodup ∧ leaves.length = m - 1 ∧
      ∀ w ∈ leaves, w < G.n ∧ G.adj v w = true ∧ w ≠ v := by
  obtain ⟨v, hv, hdeg⟩ := hex
  let nbrs := nbrsIn G (verts G) v
  let leaves := nbrs.take (m - 1)
  have hlen_nbrs : m - 1 ≤ nbrs.length := by
    change k ≤ (nbrsIn G (verts G) v).length at hdeg
    dsimp only [nbrs]; omega
  have hnd_nbrs : nbrs.Nodup := nodup_filter List.nodup_range
  have hnd_leaves : leaves.Nodup := by
    have aux : ∀ (L : List Nat) (t : Nat), L.Nodup → (L.take t).Nodup := by
      intro L t h
      induction L generalizing t with
      | nil => simp
      | cons x xs ih =>
          cases t with
          | zero => simp
          | succ t =>
              have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
              simp only [List.take_succ_cons]
              refine List.nodup_cons.mpr ⟨?_, ih t hxs⟩
              intro hm; exact hnot (List.mem_of_mem_take hm)
    exact aux nbrs (m - 1) hnd_nbrs
  refine ⟨v, leaves, hv, hnd_leaves, ?_, ?_⟩
  · dsimp only [leaves]
    rw [List.length_take]
    omega
  · intro w hw
    have hw_nbrs : w ∈ nbrs := List.mem_of_mem_take hw
    have ⟨hw_range, hadj⟩ := List.mem_filter.mp hw_nbrs
    have hw_lt : w < G.n := List.mem_range.mp hw_range
    have hne : w ≠ v := by
      intro heq; subst heq; rw [G.loopless w] at hadj; cases hadj
    exact ⟨hw_lt, hadj, hne⟩

/-- Core pruning lemma: if `sumDegIn G H > 2 * (d - 1) * H.length` on a `Nodup`
list `H` of vertices `< G.n` (with `1 <= d`), then `H` contains a nonempty
`Nodup` subset `K` with minimum induced degree `>= d`. -/
theorem exists_min_deg_of_sumDegIn (G : SimpleGraphN) (d : Nat) (hd : 1 ≤ d) :
    ∀ (sz : Nat) (H : List Nat),
      H.length = sz → H.Nodup → (∀ v ∈ H, v < G.n) →
      2 * (d - 1) * H.length < sumDegIn G H →
      ∃ K : List Nat,
        K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v ∈ H) ∧ (∀ v ∈ K, d ≤ degIn G K v) := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro H hlen hnd hsub hsum
      by_cases hall : ∀ v ∈ H, d ≤ degIn G H v
      · have hne : H ≠ [] := by
          intro hnil; rw [hnil] at hsum; simp [sumDegIn] at hsum
        exact ⟨H, hne, hnd, fun _ h => h, hall⟩
      · have hex : ∃ u ∈ H, degIn G H u < d := by
          by_cases h0 : ∃ u ∈ H, degIn G H u < d
          · exact h0
          · exfalso; apply hall; intro v hv
            by_cases hdv : d ≤ degIn G H v
            · exact hdv
            · exact False.elim (h0 ⟨v, hv, by omega⟩)
        obtain ⟨u, hu, hdu⟩ := hex
        let H' := H.filter (fun w => decide (w ≠ u))
        have hlen_lt : H'.length < H.length := by
          have hsplit : ∀ L : List Nat,
              L.length = (L.filter (fun w => decide (w ≠ u))).length +
                         (L.filter (fun w => decide (w = u))).length := by
            intro L
            induction L with
            | nil => simp
            | cons x xs ihl =>
                by_cases hx : x = u
                · simp only [List.filter_cons, show decide (x ≠ u) = false by simp [hx],
                    show decide (x = u) = true by simp [hx],
                    Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihl]
                  omega
                · simp only [List.filter_cons, show decide (x ≠ u) = true by simp [hx],
                    show decide (x = u) = false by simp [hx],
                    Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihl]
                  omega
          have hhit : 1 ≤ (H.filter (fun w => decide (w = u))).length := by
            have aux : ∀ L : List Nat, u ∈ L → 1 ≤ (L.filter (fun w => decide (w = u))).length := by
              intro L hm
              induction L with
              | nil => simp at hm
              | cons x xs ihl =>
                  rcases List.mem_cons.mp hm with rfl | hxs
                  · simp
                  · have := ihl hxs
                    simp only [List.filter_cons]
                    cases decide (x = u) <;> simp <;> omega
            exact aux H hu
          have hs := hsplit H
          dsimp only [H']
          omega
        have hlen_eq : H'.length = H.length - 1 := by
          have hhit1 : (H.filter (fun w => decide (w = u))).length = 1 := by
            have aux : ∀ L : List Nat, L.Nodup → u ∈ L →
                (L.filter (fun w => decide (w = u))).length = 1 := by
              intro L hL hm
              induction L with
              | nil => simp at hm
              | cons x xs ihl =>
                  have ⟨hnot, hxs⟩ := List.nodup_cons.mp hL
                  rcases List.mem_cons.mp hm with rfl | hxs_mem
                  · have hnone : xs.filter (fun w => decide (w = u)) = [] := by
                      apply List.filter_eq_nil_iff.mpr
                      intro w hw; simp [show w ≠ u from fun h => hnot (h ▸ hw)]
                    simp [hnone]
                  · have hne : x ≠ u := fun h => hnot (h ▸ hxs_mem)
                    simp only [List.filter_cons, show decide (x = u) = false by simp [hne],
                      Bool.false_eq_true, ite_false]
                    exact ihl hxs hxs_mem
            exact aux H hnd hu
          have hsplit : ∀ L : List Nat,
              L.length = (L.filter (fun w => decide (w ≠ u))).length +
                         (L.filter (fun w => decide (w = u))).length := by
            intro L
            induction L with
            | nil => simp
            | cons x xs ihl =>
                by_cases hx : x = u
                · simp only [List.filter_cons, show decide (x ≠ u) = false by simp [hx],
                    show decide (x = u) = true by simp [hx],
                    Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihl]
                  omega
                · simp only [List.filter_cons, show decide (x ≠ u) = true by simp [hx],
                    show decide (x = u) = false by simp [hx],
                    Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihl]
                  omega
          have hs := hsplit H
          dsimp only [H']
          omega
        have hdrop := sumDegIn_filter_ne G hnd hu
        have hsum' : 2 * (d - 1) * H'.length < sumDegIn G H' := by
          have hmul : 2 * (d - 1) * H.length = 2 * (d - 1) * H'.length + 2 * (d - 1) := by
            rw [show H.length = H'.length + 1 by omega, Nat.mul_add, Nat.mul_one]
          change sumDegIn G H' + 2 * degIn G H u = sumDegIn G H at hdrop
          omega
        have hnd' : H'.Nodup := nodup_filter hnd
        have hsub' : ∀ v ∈ H', v < G.n := fun v hv => hsub v (List.mem_filter.mp hv).1
        obtain ⟨K, hKne, hKnd, hKsub, hKdeg⟩ := ih H'.length (by omega) H' rfl hnd' hsub' hsum'
        exact ⟨K, hKne, hKnd, fun v hv => (List.mem_filter.mp (hKsub v hv)).1, hKdeg⟩

/-- Theorem 2: Under Komlos-Sos's hypothesis (`>= n/2` vertices of degree `>= k`),
if `4 * (d - 1) < k` (with `1 <= d`, `1 <= n`), then `G` contains a nonempty
`Nodup` subgraph `K` with minimum induced degree `>= d`. -/
theorem erdos580_exists_min_deg_subgraph (G : SimpleGraphN) (k d : Nat)
    (hn : 1 ≤ G.n) (hd : 1 ≤ d)
    (hbig : G.n ≤ 2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length)
    (hkd : 4 * (d - 1) < k) :
    ∃ K : List Nat,
      K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v < G.n) ∧ (∀ v ∈ K, d ≤ degIn G K v) := by
  have hsd := sumDegIn_ge_filter_mul G (verts G) k
  have h2sd : G.n * k ≤ 2 * sumDegIn G (verts G) := by
    have h1 : G.n * k ≤ (2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length) * k :=
      Nat.mul_le_mul_right k hbig
    have h2 : (2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length) * k =
        2 * (((verts G).filter (fun v => decide (k ≤ deg G v))).length * k) := by
      rw [Nat.mul_assoc]
    change G.n * k ≤ 2 * sumDegIn G (verts G)
    change ((verts G).filter (fun v => decide (k ≤ deg G v))).length * k ≤ sumDegIn G (verts G) at hsd
    omega
  have hlt : 2 * (d - 1) * (verts G).length < sumDegIn G (verts G) := by
    have hlen : (verts G).length = G.n := by simp [verts]
    rw [hlen]
    have hmul_lt : G.n * (4 * (d - 1)) < G.n * k :=
      Nat.mul_lt_mul_of_pos_left hkd (by omega)
    have hcomm : G.n * (4 * (d - 1)) = 2 * (2 * (d - 1) * G.n) := by
      rw [show 4 * (d - 1) = 2 * (2 * (d - 1)) by omega]
      rw [← Nat.mul_assoc, Nat.mul_comm G.n 2, Nat.mul_assoc, Nat.mul_comm G.n (2 * (d - 1))]
    omega
  obtain ⟨K, hKne, hKnd, hKsub, hKdeg⟩ :=
    exists_min_deg_of_sumDegIn G d hd (verts G).length (verts G) rfl
      List.nodup_range (fun v hv => List.mem_range.mp hv) hlt
  exact ⟨K, hKne, hKnd, fun v hv => List.mem_range.mp (hKsub v hv), hKdeg⟩

/-- Helper: picking a fresh neighbor in a subgraph of minimum degree `>= d`. -/
theorem exists_fresh_nbr (G : SimpleGraphN) {K used : List Nat} {p d : Nat}
    (_hpK : p ∈ K) (hKnd : K.Nodup) (hdeg : d ≤ degIn G K p) (hused : used.length < d) :
    ∃ v : Nat, v ∈ K ∧ G.adj p v = true ∧ v ∉ used := by
  let N := nbrsIn G K p
  have hN_nd : N.Nodup := nodup_filter hKnd
  have hlen : used.length < N.length := by
    change d ≤ (nbrsIn G K p).length at hdeg
    dsimp only [N]; omega
  by_cases hex : ∃ v ∈ N, v ∉ used
  · obtain ⟨v, hvN, hvnot⟩ := hex
    have ⟨hvK, hadj⟩ := List.mem_filter.mp hvN
    exact ⟨v, hvK, hadj, hvnot⟩
  · exfalso
    have hsub : ∀ v ∈ N, v ∈ used := by
      intro v hv
      by_cases hm : v ∈ used
      · exact hm
      · exact False.elim (hex ⟨v, hv, hm⟩)
    have hle : N.length ≤ used.length := by
      have aux : ∀ (L M : List Nat), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length := by
        intro L M hL hS
        induction L generalizing M with
        | nil => simp
        | cons x xs ih =>
            have ⟨hnot, hxs⟩ := List.nodup_cons.mp hL
            have hxM : x ∈ M := hS x (by simp)
            let M' := M.filter (fun y => decide (y ≠ x))
            have hMlen : M.length = M'.length + (M.filter (fun y => decide (y = x))).length := by
              have f : ∀ W : List Nat,
                  W.length = (W.filter (fun y => decide (y ≠ x))).length +
                             (W.filter (fun y => decide (y = x))).length := by
                intro W
                induction W with
                | nil => simp
                | cons y ys ihy =>
                    by_cases h : y = x
                    · simp only [List.filter_cons, show decide (y ≠ x) = false by simp [h],
                        show decide (y = x) = true by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
                    · simp only [List.filter_cons, show decide (y ≠ x) = true by simp [h],
                        show decide (y = x) = false by simp [h],
                        Bool.false_eq_true, ite_true, ite_false, List.length_cons, ihy]
                      omega
              exact f M
            have hhit : 1 ≤ (M.filter (fun y => decide (y = x))).length := by
              have f : ∀ W : List Nat, x ∈ W → 1 ≤ (W.filter (fun y => decide (y = x))).length := by
                intro W hm
                induction W with
                | nil => simp at hm
                | cons y ys ihy =>
                    rcases List.mem_cons.mp hm with rfl | hys
                    · simp
                    · have := ihy hys
                      simp only [List.filter_cons]
                      cases decide (y = x) <;> simp <;> omega
              exact f M hxM
            have hsub' : ∀ y ∈ xs, y ∈ M' := fun y hy =>
              List.mem_filter.mpr ⟨hS y (by simp [hy]), by
                have hne : y ≠ x := fun h => hnot (h ▸ hy)
                simp [hne]⟩
            have := ih M' hxs hsub'
            simp only [List.length_cons]
            omega
      exact aux N used hN_nd hsub
    omega

/-- Since `G` is loopless, when `p ∈ used` and `used.length ≤ d`, there is still a
fresh neighbor of `p` in `K` avoiding all of `used`. -/
theorem exists_fresh_nbr_of_mem (G : SimpleGraphN) {K used : List Nat} {p d : Nat}
    (hpK : p ∈ K) (hp_used : p ∈ used) (hKnd : K.Nodup)
    (hdeg : d ≤ degIn G K p) (hused : used.length ≤ d) :
    ∃ v : Nat, v ∈ K ∧ G.adj p v = true ∧ v ∉ used := by
  let used' := used.filter (fun w => decide (w ≠ p))
  have hlen_lt : used'.length < used.length := by
    have hsplit : ∀ L : List Nat,
        L.length = (L.filter (fun w => decide (w ≠ p))).length +
                   (L.filter (fun w => decide (w = p))).length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
          by_cases hx : x = p
          · simp only [List.filter_cons, show decide (x ≠ p) = false by simp [hx],
              show decide (x = p) = true by simp [hx],
              Bool.false_eq_true, ite_true, ite_false, List.length_cons, ih]
            omega
          · simp only [List.filter_cons, show decide (x ≠ p) = true by simp [hx],
              show decide (x = p) = false by simp [hx],
              Bool.false_eq_true, ite_true, ite_false, List.length_cons, ih]
            omega
    have hhit : 1 ≤ (used.filter (fun w => decide (w = p))).length := by
      have aux : ∀ L : List Nat, p ∈ L → 1 ≤ (L.filter (fun w => decide (w = p))).length := by
        intro L hm
        induction L with
        | nil => simp at hm
        | cons x xs ih =>
            rcases List.mem_cons.mp hm with rfl | hxs
            · simp
            · have := ih hxs
              simp only [List.filter_cons]
              cases decide (x = p) <;> simp <;> omega
      exact aux used hp_used
    have hs := hsplit used
    dsimp only [used']
    omega
  obtain ⟨v, hvK, hadj, hvnot⟩ := exists_fresh_nbr G hpK hKnd hdeg (by omega : used'.length < d)
  refine ⟨v, hvK, hadj, ?_⟩
  intro hvu
  have hne : v ≠ p := by
    intro heq; subst heq; rw [G.loopless v] at hadj; cases hadj
  exact hvnot (List.mem_filter.mpr ⟨hvu, by simp [hne]⟩)

/-- Greedy rooted tree / forest embedding into any `Nodup` subgraph `K` of
minimum degree `>= d`. -/
theorem greedy_embed_aux (G : SimpleGraphN) {K : List Nat} {d : Nat}
    (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v < G.n) (hKdeg : ∀ v ∈ K, d ≤ degIn G K v) :
    (∀ (t : RTree) (r : Nat) (used : List Nat),
      r ∈ K → r ∉ used → used.length + t.size ≤ d + 1 →
      ∃ vt : List Nat,
        EmbedsIn G t r vt ∧
        vt.length = t.size ∧
        (∀ v ∈ vt, v ∈ K) ∧
        (∀ v ∈ vt, v ∉ used))
    ∧
    (∀ (ts : List RTree) (p : Nat) (used : List Nat),
      p ∈ K → p ∈ used → used.length + forestSize ts ≤ d + 1 →
      ∃ vts : List Nat,
        EmbedsForestIn G p ts vts ∧
        vts.length = forestSize ts ∧
        (∀ v ∈ vts, v ∈ K) ∧
        (∀ v ∈ vts, v ∉ used)) := by
  have ht_fn : ∀ (sz : Nat) (t : RTree) (r : Nat) (used : List Nat),
      t.size = sz → r ∈ K → r ∉ used → used.length + t.size ≤ d + 1 →
      ∃ vt : List Nat,
        EmbedsIn G t r vt ∧
        vt.length = t.size ∧
        (∀ v ∈ vt, v ∈ K) ∧
        (∀ v ∈ vt, v ∉ used) := by
    intro sz
    induction sz using Nat.strongRecOn with
    | ind sz ih_t =>
        have hf : ∀ (ts : List RTree) (p : Nat) (used : List Nat),
            forestSize ts < sz → p ∈ K → p ∈ used → used.length + forestSize ts ≤ d + 1 →
            ∃ vts : List Nat,
              EmbedsForestIn G p ts vts ∧
              vts.length = forestSize ts ∧
              (∀ v ∈ vts, v ∈ K) ∧
              (∀ v ∈ vts, v ∉ used) := by
          intro ts
          induction ts with
          | nil =>
              intro p used _ _ _ _
              exact ⟨[], EmbedsForestIn.nil, rfl, by simp, by simp⟩
          | cons t ts ih_f =>
              intro p used hlt hpK hp_used hbound
              have ht_pos : 1 ≤ t.size := RTree.size_pos t
              have hfs_eq : forestSize (t :: ts) = t.size + forestSize ts := rfl
              obtain ⟨r, hrK, hadj, hr_not_used⟩ :=
                exists_fresh_nbr_of_mem G hpK hp_used hKnd (hKdeg p hpK) (by omega)
              obtain ⟨vt, hvt_emb, hvt_len, hvt_K, hvt_disj⟩ :=
                ih_t t.size (by omega) t r used rfl hrK hr_not_used (by omega)
              let used' := vt ++ used
              have hused'_len : used'.length = vt.length + used.length := by
                simp [used']
              have hp_used' : p ∈ used' := by
                simp [used', hp_used]
              obtain ⟨vts, hvts_emb, hvts_len, hvts_K, hvts_disj⟩ :=
                ih_f p used' (by omega) hpK hp_used' (by omega)
              refine ⟨vt ++ vts,
                EmbedsForestIn.cons hadj hvt_emb hvts_emb ?_,
                by simp [hvt_len, hvts_len, forestSize],
                ?_, ?_⟩
              · intro x hxt hxs
                exact hvts_disj x hxs (by simp [used', hxt])
              · intro v hv
                rcases List.mem_append.mp hv with h | h
                · exact hvt_K v h
                · exact hvts_K v h
              · intro v hv hvu
                rcases List.mem_append.mp hv with h | h
                · exact hvt_disj v h hvu
                · exact hvts_disj v h (by simp [used', hvu])
        intro t r used hsz hrK hr_not hbound
        cases t with
        | node cs =>
            have hsz_eq : (RTree.node cs).size = 1 + forestSize cs := rfl
            obtain ⟨vcs, hvcs_emb, hvcs_len, hvcs_K, hvcs_disj⟩ :=
              hf cs r (r :: used) (by omega) hrK (by simp) (by simp; omega)
            have hnd_all : (r :: vcs).Nodup := by
              refine List.nodup_cons.mpr ⟨fun hrm => hvcs_disj r hrm (by simp), ?_⟩
              have aux : ∀ (p : Nat) (fs : List RTree) (vs : List Nat),
                  EmbedsForestIn G p fs vs → vs.Nodup := by
                intro p fs
                induction fs with
                | nil =>
                    intro vs he
                    cases he
                    exact List.nodup_nil
                | cons t ts ih_e =>
                    intro vs he
                    cases he with
                    | cons _ ht_e hts_e hdisj =>
                        have hvt_nd : ∀ {t' r' vt'}, EmbedsIn G t' r' vt' → vt'.Nodup := by
                          intro t' r' vt' he'
                          cases he' with
                          | mk _ _ hnd' _ => exact hnd'
                        have aux_app : ∀ {L1 L2 : List Nat},
                            L1.Nodup → L2.Nodup → (∀ x ∈ L1, x ∉ L2) → (L1 ++ L2).Nodup := by
                          intro L1 L2 h1 h2 hd
                          induction L1 with
                          | nil => exact h2
                          | cons a as iha =>
                              have ⟨ha, has⟩ := List.nodup_cons.mp h1
                              refine List.nodup_cons.mpr ⟨?_, iha has (fun x hx => hd x (by simp [hx]))⟩
                              intro hm
                              rcases List.mem_append.mp hm with h | h
                              · exact ha h
                              · exact hd a (by simp) h
                        exact aux_app (hvt_nd ht_e) (ih_e _ hts_e) hdisj
              exact aux r cs vcs hvcs_emb
            refine ⟨r :: vcs,
              EmbedsIn.mk (hKsub r hrK) (fun v hv => hKsub v (hvcs_K v hv)) hnd_all hvcs_emb,
              by simp [hvcs_len, RTree.size]; omega,
              ?_, ?_⟩
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | h
              · exact hrK
              · exact hvcs_K v h
            · intro v hv hvu
              rcases List.mem_cons.mp hv with rfl | h
              · exact hr_not hvu
              · exact hvcs_disj v h (by simp [hvu])
  refine ⟨fun t r used hr hnot hb => ht_fn t.size t r used rfl hr hnot hb, ?_⟩
  intro ts p used hpK hp_used hbound
  induction ts generalizing used with
  | nil => exact ⟨[], EmbedsForestIn.nil, rfl, by simp, by simp⟩
  | cons t ts ih_f =>
      have ht_pos : 1 ≤ t.size := RTree.size_pos t
      have hfs_eq : forestSize (t :: ts) = t.size + forestSize ts := rfl
      obtain ⟨r, hrK, hadj, hr_not_used⟩ :=
        exists_fresh_nbr_of_mem G hpK hp_used hKnd (hKdeg p hpK) (by omega)
      obtain ⟨vt, hvt_emb, hvt_len, hvt_K, hvt_disj⟩ :=
        ht_fn t.size t r used rfl hrK hr_not_used (by omega)
      let used' := vt ++ used
      have hused'_len : used'.length = vt.length + used.length := by simp [used']
      have hp_used' : p ∈ used' := by simp [used', hp_used]
      obtain ⟨vts, hvts_emb, hvts_len, hvts_K, hvts_disj⟩ :=
        ih_f used' hp_used' (by omega)
      refine ⟨vt ++ vts,
        EmbedsForestIn.cons hadj hvt_emb hvts_emb ?_,
        by simp [hvt_len, hvts_len, forestSize],
        ?_, ?_⟩
      · intro x hxt hxs
        exact hvts_disj x hxs (by simp [used', hxt])
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact hvt_K v h
        · exact hvts_K v h
      · intro v hv hvu
        rcases List.mem_append.mp hv with h | h
        · exact hvt_disj v h hvu
        · exact hvts_disj v h (by simp [used', hvu])

/-- Theorem 3: Every nonempty finite subgraph `K` with minimum induced degree `>= d`
embeds every rooted tree `T` of size `<= d + 1` rooted at any vertex `r ∈ K`. -/
theorem erdos580_tree_embed_of_min_deg (G : SimpleGraphN) {K : List Nat} {d : Nat}
    (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v < G.n) (hKdeg : ∀ v ∈ K, d ≤ degIn G K v)
    (T : RTree) (hT : T.size ≤ d + 1) {r : Nat} (hr : r ∈ K) :
    ∃ vt : List Nat, EmbedsIn G T r vt ∧ vt.length = T.size ∧ ∀ v ∈ vt, v ∈ K := by
  obtain ⟨vt, hemb, hlen, hK, _⟩ :=
    (greedy_embed_aux G hKnd hKsub hKdeg).1 T r [] hr (by simp) (by simp [hT])
  exact ⟨vt, hemb, hlen, hK⟩

/-- Theorem 4 (Komlos-Sos 1/4 bound): For ALL `n >= 1`, ALL simple graphs `G`,
ALL `k`, and ALL rooted trees `T` with `2 <= T.size` and `4 * (T.size - 2) < k`:
if at least `n / 2` vertices of `G` have degree `>= k`, then `T` embeds
injectively into `G`. -/
theorem erdos580_komlos_sos_quarter (G : SimpleGraphN) (k : Nat) (T : RTree)
    (hn : 1 ≤ G.n) (hT2 : 2 ≤ T.size) (hkT : 4 * (T.size - 2) < k)
    (hbig : G.n ≤ 2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length) :
    ∃ (r : Nat) (vt : List Nat), EmbedsIn G T r vt ∧ vt.length = T.size := by
  let d := T.size - 1
  have hd1 : 1 ≤ d := by omega
  have hkd : 4 * (d - 1) < k := by dsimp only [d]; omega
  obtain ⟨K, hKne, hKnd, hKsub, hKdeg⟩ :=
    erdos580_exists_min_deg_subgraph G k d hn hd1 hbig hkd
  obtain ⟨r, hr⟩ : ∃ r : Nat, r ∈ K := by
    cases K with
    | nil => exact False.elim (hKne rfl)
    | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨vt, hemb, hlen, _⟩ :=
    erdos580_tree_embed_of_min_deg G hKnd hKsub hKdeg T (by dsimp only [d]; omega) hr
  exact ⟨r, vt, hemb, hlen⟩

/-- Theorem 5 (Loebl n/2-n/2-n/2 unconditional 1/8 bound):
For ALL `n >= 1`, ALL simple graphs `G` on `n` vertices, and ALL rooted trees `T`
with `2 <= T.size` and `8 * (T.size - 2) < n`:
if at least `n / 2` vertices have degree `>= n / 2` (`n <= 2 * deg(v)`), then
`T` embeds injectively into `G`. -/
theorem erdos580_loebl_one_eighth (G : SimpleGraphN) (T : RTree)
    (hn : 1 ≤ G.n) (hT2 : 2 ≤ T.size) (hnT : 8 * (T.size - 2) < G.n)
    (hbig : G.n ≤ 2 * ((verts G).filter (fun v => decide (G.n ≤ 2 * deg G v))).length) :
    ∃ (r : Nat) (vt : List Nat), EmbedsIn G T r vt ∧ vt.length = T.size := by
  let k := (G.n + 1) / 2
  have hbig_k : G.n ≤ 2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length := by
    have heq : (verts G).filter (fun v => decide (G.n ≤ 2 * deg G v)) =
        (verts G).filter (fun v => decide (k ≤ deg G v)) := by
      apply List.filter_congr
      intro v _
      dsimp only [k]
      by_cases h : G.n ≤ 2 * deg G v
      · simp [h, show (G.n + 1) / 2 ≤ deg G v by omega]
      · simp [h, show ¬ (G.n + 1) / 2 ≤ deg G v by omega]
    rwa [← heq]
  have hkT : 4 * (T.size - 2) < k := by dsimp only [k]; omega
  exact erdos580_komlos_sos_quarter G k T hn hT2 hkT hbig_k

#print axioms erdos580_star_embed
#print axioms erdos580_exists_min_deg_subgraph
#print axioms erdos580_tree_embed_of_min_deg
#print axioms erdos580_komlos_sos_quarter
#print axioms erdos580_loebl_one_eighth

end Erdos580
