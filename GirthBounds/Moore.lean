import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Moore bounds from ordinary girth

Everything here is derived from Mathlib's `SimpleGraph.egirth`; no expansion hypothesis is assumed.
The key step is a local fork exclusion: two distinct neighbors of `x` joined by a walk avoiding `x`
produce a genuine cycle through `x`.
-/

namespace GirthBounds

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Fork exclusion.** Two distinct neighbors `a, b` of `x` joined by a walk `w` that avoids `x`
yield a cycle through `x` of length at most `w.length + 2`. -/
theorem exists_cycle_of_fork {x a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b)
    (w : G.Walk a b) (hx : x ∉ w.support) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length ≤ w.length + 2 := by
  classical
  have hxP : x ∉ w.bypass.support := fun h => hx (w.support_bypass_subset_support h)
  refine ⟨Walk.cons ha (w.bypass.concat hb.symm), ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨w.bypass_isPath.concat hxP hb.symm, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hxP (w.bypass.fst_mem_support_of_mem_edges h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hb.ne h
      · exact hab h
  · have := w.length_bypass_le_length
    simp only [Walk.length_cons, Walk.length_concat]
    omega

/-- A walk from `u` no longer than the distance from `u` to `x`, ending elsewhere, avoids `x`. -/
theorem notMem_support_of_length_le_edist {u x a : V} (p : G.Walk u a) (hxa : x ≠ a)
    (h : (p.length : ℕ∞) ≤ G.edist u x) : x ∉ p.support := by
  classical
  intro hx
  have h1 := Walk.length_takeUntil_lt_length hx hxa
  have h2 : (p.length : ℕ∞) ≤ (p.takeUntil x hx).length := h.trans (edist_le _)
  have h3 : p.length ≤ (p.takeUntil x hx).length := by exact_mod_cast h2
  omega

/-- A vertex at distance at least `t` from `u` has at most one neighbor within distance `t` of `u`,
provided there is no cycle of length at most `2 * t + 2`. -/
theorem near_neighbor_unique {t : ℕ} (hg : ((2 * t + 2 : ℕ) : ℕ∞) < G.egirth) {u x a b : V}
    (hx : (t : ℕ∞) ≤ G.edist u x) (ha : G.Adj x a) (hb : G.Adj x b)
    (hat : G.edist u a ≤ t) (hbt : G.edist u b ≤ t) : a = b := by
  by_contra hab
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hat)
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hbt)
  have hpx := notMem_support_of_length_le_edist p ha.ne ((hp.le.trans hat).trans hx)
  have hqx := notMem_support_of_length_le_edist q hb.ne ((hq.le.trans hbt).trans hx)
  have hpt : p.length ≤ t := by exact_mod_cast hp.le.trans hat
  have hqt : q.length ≤ t := by exact_mod_cast hq.le.trans hbt
  obtain ⟨c, hc, hcl⟩ := exists_cycle_of_fork ha hb hab (p.reverse.append q) (by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
    exact not_or.2 ⟨hpx, hqx⟩)
  have h1 := hg.trans_le hc.egirth_le_length
  have h2 : 2 * t + 2 < c.length := by exact_mod_cast h1
  simp only [Walk.length_append, Walk.length_reverse] at hcl
  omega

/-- Distances from `u` to adjacent vertices differ by at most one. -/
theorem edist_le_add_one_of_adj {u x a : V} (h : G.Adj x a) :
    G.edist u a ≤ G.edist u x + 1 := by
  have := G.edist_triangle (u := u) (v := x) (w := a)
  rwa [edist_eq_one_iff_adj.2 h] at this

section Layers

variable [Fintype V]

open Classical in
/-- The set of vertices at distance exactly `t` from `u`. -/
noncomputable def layer (G : SimpleGraph V) (u : V) (t : ℕ) : Finset V :=
  univ.filter fun x => G.edist u x = t

theorem mem_layer {u x : V} {t : ℕ} : x ∈ layer G u t ↔ G.edist u x = t := by
  simp [layer]

theorem card_layer_zero (u : V) : #(layer G u 0) = 1 := by
  classical
  have : layer G u 0 = {u} := by
    ext x
    rw [mem_layer, Nat.cast_zero, edist_eq_zero_iff, mem_singleton, eq_comm]
  simp [this]

theorem card_layer_one [DecidableRel G.Adj] (u : V) : #(layer G u 1) = G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [mem_layer]

theorem disjoint_layer (u : V) {s t : ℕ} (hst : s ≠ t) :
    Disjoint (layer G u s) (layer G u t) := by
  rw [Finset.disjoint_left]
  intro x hs ht
  rw [mem_layer] at hs ht
  exact hst (by exact_mod_cast hs.symm.trans ht)

/-- **Layer growth.** With minimum degree `≥ d` and no cycle of length `≤ 2 * t + 2`, each distance
layer grows by a factor of at least `d - 1` from radius `t` to `t + 1`. -/
theorem card_layer_succ [DecidableRel G.Adj] {d t : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (hg : ((2 * t + 2 : ℕ) : ℕ∞) < G.egirth) (u : V) :
    #(layer G u t) * (d - 1) ≤ #(layer G u (t + 1)) := by
  classical
  have key := card_mul_le_card_mul (s := layer G u t) (t := layer G u (t + 1)) (m := d - 1)
    (n := 1) G.Adj ?_ ?_
  · simpa using key
  · intro x hx
    rw [mem_layer] at hx
    have hnear : #{a ∈ G.neighborFinset x | G.edist u a ≤ t} ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter, mem_neighborFinset] at ha hb
      exact near_neighbor_unique hg hx.ge ha.1 hb.1 ha.2 hb.2
    have hfar : ({a ∈ G.neighborFinset x | ¬ G.edist u a ≤ t} : Finset V) ⊆
        (layer G u (t + 1)).bipartiteAbove G.Adj x := by
      intro a ha
      rw [mem_filter, mem_neighborFinset] at ha
      rw [mem_bipartiteAbove, mem_layer]
      refine ⟨le_antisymm ?_ ?_, ha.1⟩
      · have := edist_le_add_one_of_adj (u := u) ha.1
        rw [hx] at this
        exact_mod_cast this
      · have := Order.add_one_le_of_lt (not_le.1 ha.2)
        exact_mod_cast this
    have hsum := card_filter_add_card_filter_not (s := G.neighborFinset x)
      (fun a => G.edist u a ≤ t)
    have hle := card_le_card hfar
    have hdx := hd x
    rw [← card_neighborFinset_eq_degree] at hdx
    omega
  · intro y hy
    rw [mem_layer] at hy
    rw [card_le_one]
    intro a ha b hb
    rw [mem_bipartiteBelow, mem_layer] at ha hb
    refine near_neighbor_unique hg (u := u) (x := y) ?_ ha.2.symm hb.2.symm ha.1.le hb.1.le
    rw [hy]
    exact_mod_cast Nat.le_succ t

/-- Geometric growth of layers: `(d - 1) ^ r ≤ #(layer r)`. -/
theorem pow_le_card_layer [DecidableRel G.Adj] {d r : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (hg : ((2 * r : ℕ) : ℕ∞) < G.egirth) (u : V) : (d - 1) ^ r ≤ #(layer G u r) := by
  induction r with
  | zero => simp [card_layer_zero]
  | succ r ih =>
    have h1 := ih (lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * r ≤ 2 * (r + 1))) hg)
    calc (d - 1) ^ (r + 1) = (d - 1) ^ r * (d - 1) := pow_succ _ _
      _ ≤ #(layer G u r) * (d - 1) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := card_layer_succ hd hg u

/-- Sharp geometric growth: `d * (d - 1) ^ r ≤ #(layer (r + 1))`. -/
theorem mul_pow_le_card_layer_succ [DecidableRel G.Adj] {d r : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (hg : ((2 * (r + 1) : ℕ) : ℕ∞) < G.egirth) (u : V) :
    d * (d - 1) ^ r ≤ #(layer G u (r + 1)) := by
  induction r with
  | zero => simpa [card_layer_one] using hd u
  | succ r ih =>
    have h1 := ih (lt_of_le_of_lt
      (by exact_mod_cast (by omega : 2 * (r + 1) ≤ 2 * (r + 1 + 1))) hg)
    calc d * (d - 1) ^ (r + 1) = d * (d - 1) ^ r * (d - 1) := by rw [pow_succ, mul_assoc]
      _ ≤ #(layer G u (r + 1)) * (d - 1) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := card_layer_succ hd hg u

/-- Distinct layers around one root are disjoint, so their sizes sum to at most `|V|`. -/
theorem sum_card_layer_le (u : V) (r : ℕ) :
    ∑ i ∈ range r, #(layer G u i) ≤ Fintype.card V := by
  classical
  rw [← card_biUnion fun i _ j _ hij => disjoint_layer u hij]
  exact card_le_univ _

/-- **Moore bound, full geometric series.** A finite nonempty graph of minimum degree `≥ d`
with no cycle of length `≤ 2 * r` has at least `1 + d * ∑_{i < r} (d - 1) ^ i` vertices. -/
theorem moore_bound_sum [Nonempty V] [DecidableRel G.Adj] {d r : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (hg : ((2 * r : ℕ) : ℕ∞) < G.egirth) :
    1 + d * ∑ i ∈ range r, (d - 1) ^ i ≤ Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine le_trans ?_ (sum_card_layer_le (G := G) u (r + 1))
  rw [sum_range_succ', card_layer_zero, add_comm, mul_sum]
  gcongr with i hi
  have hi' := mem_range.1 hi
  exact mul_pow_le_card_layer_succ hd
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * (i + 1) ≤ 2 * r)) hg) u

/-- **Moore bound, power form.** -/
theorem moore_bound [Nonempty V] [DecidableRel G.Adj] {d r : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (hg : ((2 * r : ℕ) : ℕ∞) < G.egirth) : (d - 1) ^ r ≤ Fintype.card V := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (pow_le_card_layer hd hg u).trans (card_le_univ _)

/-- **Moore bound, explicit cycle form**: the girth hypothesis is spelled out as the absence of
cycles of length `≤ 2 * r`. -/
theorem moore_bound_of_no_short_cycle [Nonempty V] [DecidableRel G.Adj] {d r : ℕ}
    (hd : ∀ v, d ≤ G.degree v)
    (hc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → ¬ c.length ≤ 2 * r) :
    (d - 1) ^ r ≤ Fintype.card V := by
  refine moore_bound hd (lt_of_lt_of_le (b := ((2 * r + 1 : ℕ) : ℕ∞)) ?_ ?_)
  · exact_mod_cast Nat.lt_succ_self _
  · rw [le_egirth]
    intro v c hcyc
    exact_mod_cast not_le.1 (hc v c hcyc)

omit [Fintype V] in
/-- A vertex at distance `t + 1` from `u` has a neighbor at distance `t` from `u`. -/
theorem exists_pred_of_edist {u x : V} {t : ℕ} (h : G.edist u x = ((t + 1 : ℕ) : ℕ∞)) :
    ∃ a, G.Adj x a ∧ G.edist u a = t := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (G.edist_comm.trans h)
  cases p with
  | nil => simp at hp
  | cons hadj q =>
    rename_i a
    refine ⟨a, hadj, ?_⟩
    have hq : G.edist u a ≤ t := by
      rw [edist_comm]
      refine (edist_le q).trans ?_
      rw [Walk.length_cons] at hp
      exact_mod_cast (by omega : q.length ≤ t)
    have h2 := edist_le_add_one_of_adj (u := u) hadj.symm
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top t) hq)
    rw [h, ← hm] at h2
    rw [← hm] at hq ⊢
    have h3 : t + 1 ≤ m + 1 := by exact_mod_cast h2
    have h4 : m ≤ t := by exact_mod_cast hq
    exact_mod_cast (by omega : m = t)

omit [Fintype V] in
/-- If there is no cycle of length `≤ 2 * r + 1`, no vertex is at the same distance `t ≤ r` from
both ends of an edge. -/
theorem edist_ne_of_adj {r : ℕ} (hg : ((2 * r + 1 : ℕ) : ℕ∞) < G.egirth) {u v : V}
    (huv : G.Adj u v) {t : ℕ} (ht : t ≤ r) (x : V) (hu : G.edist u x = t)
    (hv : G.edist v x = t) : False := by
  induction t generalizing x with
  | zero =>
    rw [Nat.cast_zero, edist_eq_zero_iff] at hu hv
    exact huv.ne (hu.trans hv.symm)
  | succ t ih =>
    obtain ⟨a, hxa, ha⟩ := exists_pred_of_edist hu
    obtain ⟨b, hxb, hb⟩ := exists_pred_of_edist hv
    by_cases hab : a = b
    · subst hab
      exact ih (by omega) a ha hb
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe ha
      obtain ⟨q, hq⟩ := exists_walk_of_edist_eq_coe hb
      have hpx := notMem_support_of_length_le_edist p hxa.ne
        (by rw [hu, hp]; exact_mod_cast Nat.le_succ t)
      have hqx := notMem_support_of_length_le_edist q hxb.ne
        (by rw [hv, hq]; exact_mod_cast Nat.le_succ t)
      obtain ⟨c, hc, hcl⟩ := exists_cycle_of_fork hxa hxb hab
        (p.reverse.append (Walk.cons huv q)) (by
          rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
            Walk.support_cons, List.mem_cons]
          rintro (h | h | h)
          · exact hpx h
          · exact hpx (h ▸ p.start_mem_support)
          · exact hqx h)
      have h1 := hg.trans_le hc.egirth_le_length
      have h2 : 2 * r + 1 < c.length := by exact_mod_cast h1
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons] at hcl
      omega

/-- **Edge-rooted Moore bound.** If `d ≥ 1` and there is no cycle of length `≤ 2 * r + 1`, then
`2 * (d - 1) ^ r ≤ |V|`. -/
theorem moore_bound_edge [Nonempty V] [DecidableRel G.Adj] {d r : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ v, d ≤ G.degree v) (hg : ((2 * r + 1 : ℕ) : ℕ∞) < G.egirth) :
    2 * (d - 1) ^ r ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).1 (hd1.trans (hd u))
  have hg' : ((2 * r : ℕ) : ℕ∞) < G.egirth :=
    lt_of_le_of_lt (by exact_mod_cast Nat.le_succ _) hg
  have hdisj : Disjoint (layer G u r) (layer G v r) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [mem_layer] at hx hy
    exact edist_ne_of_adj hg huv le_rfl x hx hy
  have h1 := pow_le_card_layer hd hg' u
  have h2 := pow_le_card_layer hd hg' v
  have h3 := card_le_univ (layer G u r ∪ layer G v r)
  rw [card_union_of_disjoint hdisj] at h3
  omega

end Layers

end GirthBounds
