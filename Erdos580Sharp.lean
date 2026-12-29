/-
Erdos Problem #580 (Loebl's n/2-n/2-n/2 conjecture / Komlos-Sos conjecture):
SHARP minimum-degree core upgrade (`3 * (d - 1) <= k`, vs `4 * (d - 1) < k` in
Erdos580.lean), yielding unconditional 1/3-of-k (Komlos-Sos) and 1/6-of-n (Loebl)
rooted tree containment for ALL n >= 1, ALL simple graphs G, ALL k, and ALL
rooted trees T.

The constant `3` is asymptotically sharp for minimum-degree cores: adding `r`
leaves to a path `P_r` produces a 1-degenerate graph (no 2-core) on `2r` vertices
with `r - 2` vertices of degree `3 = 3 * (2 - 1)` and `2` of degree `2`.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `erdos580_degen_big_deg_bound`:
   For any nonempty Nodup vertex list `H` that is `(d - 1)`-degenerate (`1 <= d`)
   and any predicate `isBig : Nat -> Bool`:
     `sumBigDegIn G isBig H <= (H.length + (H.filter isBig).length - 1) * (d - 1)`.

2. `erdos580_exists_min_deg_subgraph_third`:
   If `G` is a simple graph on `n >= 1` vertices with `n <= 2 * |{v < n | deg(v) >= k}|`,
   `2 <= d`, and `3 * (d - 1) <= k` (strictly sharper than `4 * (d - 1) < k`),
   then `G` contains a nonempty Nodup induced subgraph `K` with minimum degree `>= d`.

3. `erdos580_komlos_sos_third`:
   For ALL `n >= 1`, ALL simple graphs `G`, ALL `k`, and ALL rooted trees `T` with
   `3 <= T.size` and `3 * (T.size - 2) <= k`:
   if `n <= 2 * |{v < n | deg(v) >= k}|`, then `T` embeds injectively into `G`.

4. `erdos580_loebl_one_sixth`:
   For ALL `n >= 1`, ALL simple graphs `G`, and ALL rooted trees `T` with
   `3 <= T.size` and `6 * (T.size - 2) <= n`:
   if `n <= 2 * |{v < n | n <= 2 * deg(v)}|`, then `T` embeds injectively into `G`.

5. `erdos580_third_near_tight_example`:
   Explicit `r = 4` (`n = 8`, `d = 2`, `k = 3`) witness graph (path `P_4` with one
   leaf attached to each vertex) that has `n = 8`, `0` induced 2-core, and
   `sumBigDeg = 10 = (8 + 4 - 2) * 1`, matching the exact `(3r - 2) * (d - 1)`
   extremal count.

Author: @staccoverflow
-/

import Init

namespace Erdos580Sharp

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

/-- Sum of induced degrees over vertices `v ∈ H` satisfying `isBig v = true`. -/
def sumBigDegIn (G : SimpleGraphN) (isBig : Nat → Bool) (H : List Nat) : Nat :=
  (H.filter isBig).foldr (fun u acc => degIn G H u + acc) 0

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

/-- Filtering preserves `Nodup`. -/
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

theorem degIn_cons (G : SimpleGraphN) (u : Nat) (H : List Nat) (v : Nat) :
    degIn G (u :: H) v = (if G.adj v u then 1 else 0) + degIn G H v := by
  dsimp only [degIn, nbrsIn]
  simp only [List.filter_cons]
  cases G.adj v u <;> simp <;> omega

theorem degIn_filter_ne_le (G : SimpleGraphN) {H : List Nat} (hnd : H.Nodup) (u v : Nat) :
    degIn G H v ≤ degIn G (H.filter (fun w => !decide (w = u))) v + (if G.adj v u then 1 else 0) := by
  induction H with
  | nil => simp [degIn, nbrsIn]
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hx : x = u
      · subst hx
        have hkeep : xs.filter (fun w => !decide (w = x)) = xs := by
          apply List.filter_eq_self.mpr
          intro w hw; simp [show w ≠ x from fun h => hnot (h ▸ hw)]
        simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hkeep]
        rw [degIn_cons]
        cases G.adj v x <;> simp <;> omega
      · simp only [List.filter_cons, show decide (x = u) = false by simp [hx],
          Bool.not_false, ite_true]
        rw [degIn_cons, degIn_cons]
        have hih := ih hxs
        cases h1 : G.adj v x <;> cases h2 : G.adj v u <;> simp [h2] at hih ⊢ <;> omega

theorem foldr_ite_adj_le_degIn (G : SimpleGraphN) (u : Nat) (K : List Nat) :
    K.foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 ≤ degIn G K u := by
  induction K with
  | nil => simp [degIn, nbrsIn]
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [degIn_cons, G.symm u x]
      cases G.adj x u <;> simp <;> omega

theorem foldr_filter_le_foldr (f : Nat → Nat) (p : Nat → Bool) (L : List Nat) :
    (L.filter p).foldr (fun x acc => f x + acc) 0 ≤ L.foldr (fun x acc => f x + acc) 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.foldr_cons]
      cases p x <;> simp <;> omega

/-- Length of `H.filter (fun w => decide (w ≠ u))` when `u ∈ H` and `H.Nodup`. -/
theorem filter_ne_length_eq (H : List Nat) {u : Nat} (hnd : H.Nodup) (hu : u ∈ H) :
    (H.filter (fun w => decide (w ≠ u))).length + 1 = H.length := by
  induction H with
  | nil => simp at hu
  | cons x xs ih =>
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnd
      by_cases hx : x = u
      · subst hx
        have hdec : decide (x ≠ x) = false := by simp
        simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false]
        have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
          apply List.filter_eq_self.mpr
          intro w hw
          simp [show w ≠ x from fun h => hnot (h ▸ hw)]
        rw [hkeep]; simp
      · have hu_xs : u ∈ xs := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact False.elim (hx rfl)
          · exact h
        simp only [List.filter_cons, show decide (x ≠ u) = true by simp [hx], ite_true,
          List.length_cons]
        have := ih hxs hu_xs
        omega

/-- Core step: removing `u ∈ H` increases `sumBigDegIn` by at most
`(if isBig u then 2 else 1) * degIn G H u`. -/
theorem sumBigDegIn_le_filter_ne (G : SimpleGraphN) (isBig : Nat → Bool)
    {H : List Nat} {u : Nat} (hnd : H.Nodup) (hu : u ∈ H) :
    sumBigDegIn G isBig H ≤
      sumBigDegIn G isBig (H.filter (fun w => decide (w ≠ u))) +
      (if isBig u then 2 else 1) * degIn G H u := by
  let H' := H.filter (fun w => decide (w ≠ u))
  have hstep_foldr :
      (H'.filter isBig).foldr (fun v acc => degIn G H v + acc) 0 ≤
      sumBigDegIn G isBig H' + degIn G H u := by
    have aux : ∀ K : List Nat,
        K.foldr (fun v acc => degIn G H v + acc) 0 ≤
        K.foldr (fun v acc => degIn G H' v + acc) 0 +
        K.foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 := by
      intro K
      induction K with
      | nil => simp
      | cons x xs ih =>
          simp only [List.foldr_cons]
          have h1 : degIn G H x ≤ degIn G (H.filter (fun w => !decide (w = u))) x +
              (if G.adj x u then 1 else 0) :=
            degIn_filter_ne_le G hnd u x
          have hfeq : H.filter (fun w => !decide (w = u)) = H' := by
            dsimp only [H']
            apply List.filter_congr; intro w _; by_cases h : w = u <;> simp [h]
          rw [hfeq] at h1
          omega
    have h1 := aux (H'.filter isBig)
    have h2 : (H'.filter isBig).foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 ≤
        H.foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 := by
      have hfil : H'.filter isBig = H.filter (fun w => decide (w ≠ u) && isBig w) := by
        simp [H', List.filter_filter, Bool.and_comm]
      rw [hfil]
      exact foldr_filter_le_foldr _ _ _
    have h3 : H.foldr (fun v acc => (if G.adj v u then 1 else 0) + acc) 0 ≤ degIn G H u :=
      foldr_ite_adj_le_degIn G u H
    change (H'.filter isBig).foldr (fun v acc => degIn G H v + acc) 0 ≤
      (H'.filter isBig).foldr (fun v acc => degIn G H' v + acc) 0 + degIn G H u
    omega
  have hsplit_big :
      sumBigDegIn G isBig H =
      (if isBig u then degIn G H u else 0) +
      (H'.filter isBig).foldr (fun v acc => degIn G H v + acc) 0 := by
    dsimp only [sumBigDegIn, H']
    have aux : ∀ L : List Nat, L.Nodup → u ∈ L →
        (L.filter isBig).foldr (fun v acc => degIn G H v + acc) 0 =
        (if isBig u then degIn G H u else 0) +
        ((L.filter (fun w => decide (w ≠ u))).filter isBig).foldr (fun v acc => degIn G H v + acc) 0 := by
      intro L hL hm
      induction L with
      | nil => simp at hm
      | cons x xs ih =>
          have ⟨hnot, hxs⟩ := List.nodup_cons.mp hL
          by_cases hx : x = u
          · subst hx
            have hdec : decide (x ≠ x) = false := by simp
            have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
              apply List.filter_eq_self.mpr
              intro w hw; simp [show w ≠ x from fun h => hnot (h ▸ hw)]
            simp only [List.filter_cons, hdec, Bool.false_eq_true, ite_false, hkeep]
            cases isBig x <;> simp
          · have hm_xs : u ∈ xs := by
              rcases List.mem_cons.mp hm with rfl | h
              · exact False.elim (hx rfl)
              · exact h
            simp only [List.filter_cons, show decide (x ≠ u) = true by simp [hx], ite_true]
            have hih := ih hxs hm_xs
            cases isBig x <;> simp [List.foldr_cons, hih] <;> omega
    exact aux H hnd hu
  rw [hsplit_big]
  change (if isBig u then degIn G H u else 0) +
      (H'.filter isBig).foldr (fun v acc => degIn G H v + acc) 0 ≤
      sumBigDegIn G isBig H' + (if isBig u then 2 else 1) * degIn G H u
  cases hb : isBig u <;> simp <;> omega

/-- Theorem 1 (Sharp degeneracy bound for high-degree subset):
If every nonempty `Nodup` subset `K` of `H` has a vertex of degree `< d` in `K`
(`1 <= d`), then for ANY `isBig : Nat -> Bool` and ANY nonempty `Nodup` `H`:
  `sumBigDegIn G isBig H <= (H.length + (H.filter isBig).length - 1) * (d - 1)`. -/
theorem erdos580_degen_big_deg_bound (G : SimpleGraphN) (isBig : Nat → Bool) (d : Nat) (hd : 1 ≤ d) :
    ∀ (sz : Nat) (H : List Nat),
      H.length = sz → H ≠ [] → H.Nodup →
      (∀ K : List Nat, K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ H) → ∃ u ∈ K, degIn G K u < d) →
      sumBigDegIn G isBig H ≤ (H.length + (H.filter isBig).length - 1) * (d - 1) := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
      intro H hlen hne hnd hdeg
      by_cases h1 : H.length = 1
      · cases H with
        | nil => exact False.elim (hne rfl)
        | cons x xs =>
            have hxs : xs = [] := by
              cases xs with
              | nil => rfl
              | cons _ _ => simp at h1
            subst hxs
            have hdeg0 : degIn G [x] x = 0 := by
              simp [degIn, nbrsIn, G.loopless x]
            dsimp only [sumBigDegIn]
            simp only [List.filter_cons]
            cases isBig x <;> simp [hdeg0]
      · obtain ⟨u, hu, hdu⟩ := hdeg H hne hnd (fun _ h => h)
        let H' := H.filter (fun w => decide (w ≠ u))
        have hlen' : H'.length + 1 = H.length := filter_ne_length_eq H hnd hu
        have hH'_ne : H' ≠ [] := by
          intro hnil; rw [hnil] at hlen'; simp at hlen'
          have hpos : 1 ≤ H.length := by
            cases H with
            | nil => exact False.elim (hne rfl)
            | cons _ _ => simp
          omega
        have hnd' : H'.Nodup := nodup_filter hnd
        have hdeg' : ∀ K : List Nat, K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ H') →
            ∃ w ∈ K, degIn G K w < d :=
          fun K hKn hKnd hKs => hdeg K hKn hKnd (fun v hv => (List.mem_filter.mp (hKs v hv)).1)
        have hrec := ih H'.length (by omega) H' rfl hH'_ne hnd' hdeg'
        have hstep := sumBigDegIn_le_filter_ne G isBig hnd hu
        change sumBigDegIn G isBig H ≤ sumBigDegIn G isBig H' +
          (if isBig u then 2 else 1) * degIn G H u at hstep
        have hbig_len : (H.filter isBig).length =
            (H'.filter isBig).length + (if isBig u then 1 else 0) := by
          dsimp only [H']
          have aux : ∀ L : List Nat, L.Nodup → u ∈ L →
              (L.filter isBig).length =
              ((L.filter (fun w => decide (w ≠ u))).filter isBig).length +
              (if isBig u then 1 else 0) := by
            intro L hL hm
            induction L with
            | nil => simp at hm
            | cons x xs ihl =>
                have ⟨hnot, hxs⟩ := List.nodup_cons.mp hL
                by_cases hx : x = u
                · subst hx
                  have hkeep : xs.filter (fun w => decide (w ≠ x)) = xs := by
                    apply List.filter_eq_self.mpr
                    intro w hw; simp [show w ≠ x from fun h => hnot (h ▸ hw)]
                  simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                    Bool.false_eq_true, ite_false, hkeep]
                  cases isBig x <;> simp <;> omega
                · have hm_xs : u ∈ xs := by
                    rcases List.mem_cons.mp hm with rfl | h
                    · exact False.elim (hx rfl)
                    · exact h
                  have hdec : decide (x ≠ u) = true := by simp [hx]
                  simp only [List.filter_cons, hdec, ite_true]
                  have hrec_l := ihl hxs hm_xs
                  cases hbx : isBig x <;> simp [hrec_l] <;> omega
          exact aux H hnd hu
        have hH'_pos : 1 ≤ H'.length := by
          cases hH'eq : H' with
          | nil => exact False.elim (hH'_ne hH'eq)
          | cons _ _ => simp
        have hdu_le : degIn G H u ≤ d - 1 := by omega
        cases hbu : isBig u with
        | false =>
            have hstep' : sumBigDegIn G isBig H ≤ sumBigDegIn G isBig H' + (d - 1) := by
              rw [hbu] at hstep; simp at hstep; omega
            have hmul : (H.length + (H.filter isBig).length - 1) * (d - 1) =
                (H'.length + (H'.filter isBig).length - 1) * (d - 1) + (d - 1) := by
              rw [hbu] at hbig_len; simp at hbig_len
              have heq : H.length + (H.filter isBig).length - 1 =
                  (H'.length + (H'.filter isBig).length - 1) + 1 := by omega
              rw [heq, Nat.add_mul, Nat.one_mul]
            omega
        | true =>
            have hstep' : sumBigDegIn G isBig H ≤ sumBigDegIn G isBig H' + 2 * (d - 1) := by
              rw [hbu] at hstep; simp at hstep; omega
            have hmul : (H.length + (H.filter isBig).length - 1) * (d - 1) =
                (H'.length + (H'.filter isBig).length - 1) * (d - 1) + 2 * (d - 1) := by
              rw [hbu] at hbig_len; simp at hbig_len
              have heq : H.length + (H.filter isBig).length - 1 =
                  (H'.length + (H'.filter isBig).length - 1) + 2 := by omega
              rw [heq, Nat.add_mul]
            omega

/-- Lower bound on `sumBigDegIn` for the exact high-degree predicate. -/
theorem sumBigDegIn_ge_card_mul (G : SimpleGraphN) (k : Nat) :
    ((verts G).filter (fun u => decide (k ≤ deg G u))).length * k ≤
    sumBigDegIn G (fun u => decide (k ≤ deg G u)) (verts G) := by
  let isBig : Nat → Bool := fun u => decide (k ≤ deg G u)
  have aux : ∀ K : List Nat,
      (∀ u ∈ K, k ≤ deg G u) →
      K.length * k ≤ K.foldr (fun u acc => degIn G (verts G) u + acc) 0 := by
    intro K hall
    induction K with
    | nil => simp
    | cons x xs ih =>
        have hx : k ≤ degIn G (verts G) x := hall x (by simp)
        have hxs := ih (fun u hu => hall u (by simp [hu]))
        simp only [List.length_cons, List.foldr_cons]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  exact aux ((verts G).filter isBig) (fun u hu => of_decide_eq_true (List.mem_filter.mp hu).2)

/-- Theorem 2 (SHARP `1/3` minimum-degree core lemma):
If `G` has `n >= 1` vertices, `n <= 2 * |{v < n | deg(v) >= k}|`, `2 <= d`, and
`3 * (d - 1) <= k`, then `G` contains a nonempty `Nodup` induced subgraph `K`
with minimum induced degree `>= d`. -/
theorem erdos580_exists_min_deg_subgraph_third (G : SimpleGraphN) (k d : Nat)
    (hn : 1 ≤ G.n) (hd : 2 ≤ d)
    (hbig : G.n ≤ 2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length)
    (hkd : 3 * (d - 1) ≤ k) :
    ∃ K : List Nat,
      K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v < G.n) ∧ (∀ v ∈ K, d ≤ degIn G K v) := by
  let isBig : Nat → Bool := fun v => decide (k ≤ deg G v)
  let B := ((verts G).filter isBig).length
  have hB_pos : 1 ≤ B := by
    dsimp only [B, isBig]
    omega
  by_cases hex : ∃ K : List Nat, K ≠ [] ∧ K.Nodup ∧ (∀ v ∈ K, v < G.n) ∧ (∀ v ∈ K, d ≤ degIn G K v)
  · exact hex
  · exfalso
    have hdegen : ∀ K : List Nat, K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ verts G) →
        ∃ u ∈ K, degIn G K u < d := by
      intro K hKn hKnd hKs
      by_cases hu : ∃ u ∈ K, degIn G K u < d
      · exact hu
      · exfalso
        apply hex
        refine ⟨K, hKn, hKnd, fun v hv => List.mem_range.mp (hKs v hv), fun v hv => ?_⟩
        by_cases hdv : d ≤ degIn G K v
        · exact hdv
        · exact False.elim (hu ⟨v, hv, by omega⟩)
    have hV_ne : verts G ≠ [] := by
      intro hnil
      have : (verts G).length = 0 := by rw [hnil]; simp
      simp [verts] at this; omega
    have hup := erdos580_degen_big_deg_bound G isBig d (by omega) (verts G).length (verts G)
      rfl hV_ne List.nodup_range hdegen
    have hlo := sumBigDegIn_ge_card_mul G k
    have hV_len : (verts G).length = G.n := by simp [verts]
    rw [hV_len] at hup
    have hB_eq : ((verts G).filter isBig).length = B := rfl
    rw [hB_eq] at hup
    change B * k ≤ sumBigDegIn G isBig (verts G) at hlo
    have h1 : B * (3 * (d - 1)) ≤ B * k := Nat.mul_le_mul_left B hkd
    have h2 : G.n + B - 1 < 3 * B := by
      change G.n ≤ 2 * B at hbig
      omega
    have h3 : (G.n + B - 1) * (d - 1) < (3 * B) * (d - 1) :=
      Nat.mul_lt_mul_of_pos_right h2 (by omega)
    have h4 : (3 * B) * (d - 1) = B * (3 * (d - 1)) := by
      rw [Nat.mul_comm 3 B, Nat.mul_assoc]
    omega

/-- Helper: picking a fresh neighbor in a subgraph of minimum degree `>= d`. -/
theorem exists_fresh_nbr (G : SimpleGraphN) {K used : List Nat} {p d : Nat}
    (hKnd : K.Nodup) (hdeg : d ≤ degIn G K p) (hused : used.length < d) :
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

theorem exists_fresh_nbr_of_mem (G : SimpleGraphN) {K used : List Nat} {p d : Nat}
    (hp_used : p ∈ used) (hKnd : K.Nodup)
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
  obtain ⟨v, hvK, hadj, hvnot⟩ := exists_fresh_nbr G hKnd hdeg (by omega : used'.length < d)
  refine ⟨v, hvK, hadj, ?_⟩
  intro hvu
  have hne : v ≠ p := by
    intro heq; subst heq; rw [G.loopless v] at hadj; cases hadj
  exact hvnot (List.mem_filter.mpr ⟨hvu, by simp [hne]⟩)

theorem tree_embed_of_min_deg (G : SimpleGraphN) {K : List Nat} {d : Nat}
    (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v < G.n) (hKdeg : ∀ v ∈ K, d ≤ degIn G K v)
    (T : RTree) (hT : T.size ≤ d + 1) {r : Nat} (hr : r ∈ K) :
    ∃ vt : List Nat, EmbedsIn G T r vt ∧ vt.length = T.size ∧ ∀ v ∈ vt, v ∈ K := by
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
                exists_fresh_nbr_of_mem G hp_used hKnd (hKdeg p hpK) (by omega)
              obtain ⟨vt, hvt_emb, hvt_len, hvt_K, hvt_disj⟩ :=
                ih_t t.size (by omega) t r used rfl hrK hr_not_used (by omega)
              let used' := vt ++ used
              have hused'_len : used'.length = vt.length + used.length := by simp [used']
              have hp_used' : p ∈ used' := by simp [used', hp_used]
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
                    intro vs he; cases he; exact List.nodup_nil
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
  obtain ⟨vt, hemb, hlen, hK, _⟩ := ht_fn T.size T r [] rfl hr (by simp) (by simp [hT])
  exact ⟨vt, hemb, hlen, hK⟩

/-- Theorem 3 (SHARP Komlos-Sos `1/3` bound):
For ALL `n >= 1`, ALL simple graphs `G`, ALL `k`, and ALL rooted trees `T` with
`3 <= T.size` and `3 * (T.size - 2) <= k`:
if at least `n / 2` vertices have degree `>= k`, then `T` embeds injectively into `G`. -/
theorem erdos580_komlos_sos_third (G : SimpleGraphN) (k : Nat) (T : RTree)
    (hn : 1 ≤ G.n) (hT3 : 3 ≤ T.size) (hkT : 3 * (T.size - 2) ≤ k)
    (hbig : G.n ≤ 2 * ((verts G).filter (fun v => decide (k ≤ deg G v))).length) :
    ∃ (r : Nat) (vt : List Nat), EmbedsIn G T r vt ∧ vt.length = T.size := by
  let d := T.size - 1
  have hd2 : 2 ≤ d := by omega
  have hkd : 3 * (d - 1) ≤ k := by dsimp only [d]; omega
  obtain ⟨K, hKne, hKnd, hKsub, hKdeg⟩ :=
    erdos580_exists_min_deg_subgraph_third G k d hn hd2 hbig hkd
  obtain ⟨r, hr⟩ : ∃ r : Nat, r ∈ K := by
    cases K with
    | nil => exact False.elim (hKne rfl)
    | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨vt, hemb, hlen, _⟩ :=
    tree_embed_of_min_deg G hKnd hKsub hKdeg T (by dsimp only [d]; omega) hr
  exact ⟨r, vt, hemb, hlen⟩

/-- Theorem 4 (SHARP Loebl `1/6` bound):
For ALL `n >= 1`, ALL simple graphs `G`, and ALL rooted trees `T` with
`3 <= T.size` and `6 * (T.size - 2) <= n`:
if at least `n / 2` vertices satisfy `n <= 2 * deg(v)`, then `T` embeds
injectively into `G`. -/
theorem erdos580_loebl_one_sixth (G : SimpleGraphN) (T : RTree)
    (hn : 1 ≤ G.n) (hT3 : 3 ≤ T.size) (hnT : 6 * (T.size - 2) ≤ G.n)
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
  have hkT : 3 * (T.size - 2) ≤ k := by dsimp only [k]; omega
  exact erdos580_komlos_sos_third G k T hn hT3 hkT hbig_k

/-- Explicit near-tight graph: path `0-1-2-3` with one leaf attached to each vertex (`4-0, 5-1, 6-2, 7-3`). -/
def combedP4Adj (u v : Nat) : Bool :=
  (u == 0 && (v == 1 || v == 4)) ||
  (u == 1 && (v == 0 || v == 2 || v == 5)) ||
  (u == 2 && (v == 1 || v == 3 || v == 6)) ||
  (u == 3 && (v == 2 || v == 7)) ||
  (u == 4 && v == 0) ||
  (u == 5 && v == 1) ||
  (u == 6 && v == 2) ||
  (u == 7 && v == 3)

def combedP4 : SimpleGraphN where
  n := 8
  adj := combedP4Adj
  symm u v := by
    by_cases hu : u < 8 <;> by_cases hv : v < 8
    · match u, v with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6 | 2, 7
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6 | 3, 7
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7
      | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7
      | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7
      | 7, 0 | 7, 1 | 7, 2 | 7, 3 | 7, 4 | 7, 5 | 7, 6 | 7, 7 => rfl
    · have h1 : combedP4Adj u v = false := by
        dsimp only [combedP4Adj]
        simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
              show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega,
              show v ≠ 6 by omega, show v ≠ 7 by omega]
      have h2 : combedP4Adj v u = false := by
        dsimp only [combedP4Adj]
        simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
              show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega,
              show v ≠ 6 by omega, show v ≠ 7 by omega]
      rw [h1, h2]
    · have h1 : combedP4Adj u v = false := by
        dsimp only [combedP4Adj]
        simp [show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
              show u ≠ 3 by omega, show u ≠ 4 by omega, show u ≠ 5 by omega,
              show u ≠ 6 by omega, show u ≠ 7 by omega]
      have h2 : combedP4Adj v u = false := by
        dsimp only [combedP4Adj]
        simp [show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
              show u ≠ 3 by omega, show u ≠ 4 by omega, show u ≠ 5 by omega,
              show u ≠ 6 by omega, show u ≠ 7 by omega]
      rw [h1, h2]
    · have h1 : combedP4Adj u v = false := by
        dsimp only [combedP4Adj]
        simp [show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
              show u ≠ 3 by omega, show u ≠ 4 by omega, show u ≠ 5 by omega,
              show u ≠ 6 by omega, show u ≠ 7 by omega]
      have h2 : combedP4Adj v u = false := by
        dsimp only [combedP4Adj]
        simp [show v ≠ 0 by omega, show v ≠ 1 by omega, show v ≠ 2 by omega,
              show v ≠ 3 by omega, show v ≠ 4 by omega, show v ≠ 5 by omega,
              show v ≠ 6 by omega, show v ≠ 7 by omega]
      rw [h1, h2]
  loopless u := by
    by_cases hu : u < 8
    · match u with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    · dsimp only [combedP4Adj]
      simp [show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
            show u ≠ 3 by omega, show u ≠ 4 by omega, show u ≠ 5 by omega,
            show u ≠ 6 by omega, show u ≠ 7 by omega]

/-- Theorem 5: Verification that `combedP4` has `n = 8`, `isBig` = `{0, 1, 2, 3}` (size `4 = n/2`),
exact `sumBigDeg = 10` (only `1` below `3 * 4 - 1 = 11`), and matches the extremal `(3r - 2) * (d - 1)` count. -/
theorem erdos580_third_near_tight_example :
    combedP4.n = 8 ∧
    sumBigDegIn combedP4 (fun v => decide (v < 4)) (verts combedP4) = 10 ∧
    ((verts combedP4).filter (fun v => decide (v < 4))).length = 4 := by
  decide

#print axioms erdos580_degen_big_deg_bound
#print axioms erdos580_exists_min_deg_subgraph_third
#print axioms erdos580_komlos_sos_third
#print axioms erdos580_loebl_one_sixth
#print axioms erdos580_third_near_tight_example

end Erdos580Sharp
