import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic

/-!
# Chromatic cores

A finite graph that is not `q`-colorable contains a nonempty induced subgraph that is still not
`q`-colorable and has minimum degree at least `q`.
-/

namespace GirthBounds

open Finset

variable {V : Type*}

/-- An ambient function `c` colors the vertices of `S` properly. -/
def ColorsOn (G : SimpleGraph V) (S : Finset V) {q : ℕ} (c : V → Fin q) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

/-- For `q > 0`, ambient colorings on `S` are the same as colorings of the induced graph. -/
theorem induce_colorable_iff (G : SimpleGraph V) (S : Finset V) {q : ℕ} (hq : 0 < q) :
    (G.induce (S : Set V)).Colorable q ↔ ∃ c : V → Fin q, ColorsOn G S c := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun v => if h : v ∈ (S : Set V) then C ⟨v, h⟩ else ⟨0, hq⟩, ?_⟩
    intro u hu v hv huv
    have hu' : u ∈ (S : Set V) := hu
    have hv' : v ∈ (S : Set V) := hv
    simp only [hu', hv', dite_eq_left]
    exact C.valid (show (G.induce (S : Set V)).Adj ⟨u, hu'⟩ ⟨v, hv'⟩ from huv)
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => c v.1)
      (fun {u v} huv => hc u.1 u.2 v.1 v.2 huv)⟩

/-- **Color extension.** If `S \ {v}` is colored with `q` colors and `v` has fewer than `q`
neighbors in `S`, then `S` can be colored with `q` colors. -/
theorem extend_coloring [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} {q : ℕ} {c : V → Fin q} (hc : ColorsOn G (S.erase v) c)
    (hdeg : #{w ∈ S | G.Adj v w} < q) : ∃ c' : V → Fin q, ColorsOn G S c' := by
  obtain ⟨a, ha⟩ : ∃ a : Fin q, a ∉ ({w ∈ S | G.Adj v w} : Finset V).image c := by
    by_contra hall
    push Not at hall
    have h1 : (univ : Finset (Fin q)) ⊆ ({w ∈ S | G.Adj v w} : Finset V).image c :=
      fun a _ => hall a
    have h2 := (card_le_card h1).trans card_image_le
    simp only [card_univ, Fintype.card_fin] at h2
    omega
  have hfree : ∀ w ∈ S, G.Adj v w → c w ≠ a := fun w hw hvw h =>
    ha (mem_image.2 ⟨w, mem_filter.2 ⟨hw, hvw⟩, h⟩)
  refine ⟨Function.update c v a, ?_⟩
  intro x hx y hy hxy
  by_cases hxv : x = v
  · subst hxv
    have hyx : y ≠ x := hxy.ne'
    simpa [Function.update_of_ne hyx] using (hfree y hy hxy).symm
  · by_cases hyv : y = v
    · subst hyv
      simpa [Function.update_of_ne hxv] using hfree x hx hxy.symm
    · simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using
        hc x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy

/-- **Chromatic core.** A finite graph that is not `q`-colorable (`q > 0`) has a nonempty vertex
set `S` whose induced graph is not `q`-colorable and in which every degree is at least `q`. -/
theorem exists_chromatic_core [Fintype V] (G : SimpleGraph V) {q : ℕ} (hq : 0 < q)
    (hG : ¬ G.Colorable q) :
    ∃ S : Finset V, S.Nonempty ∧ ¬ (G.induce (S : Set V)).Colorable q ∧
      ∀ v : (S : Set V), q ≤ ((G.induce (S : Set V)).neighborSet v).ncard := by
  classical
  have hbad : ∃ S : Finset V, ¬ ∃ c : V → Fin q, ColorsOn G S c := by
    refine ⟨univ, ?_⟩
    rintro ⟨c, hc⟩
    exact hG ⟨SimpleGraph.Coloring.mk c
      (fun {u v} huv => hc u (mem_univ _) v (mem_univ _) huv)⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image
    (univ.filter fun S : Finset V => ¬ ∃ c : V → Fin q, ColorsOn G S c) card
    (by obtain ⟨S, hS⟩ := hbad; exact ⟨S, by simpa using hS⟩)
  have hS' : ¬ ∃ c : V → Fin q, ColorsOn G S c := (mem_filter.1 hS).2
  refine ⟨S, ?_, fun h => hS' ((induce_colorable_iff G S hq).1 h), ?_⟩
  · rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hS' ⟨fun _ => ⟨0, hq⟩, fun u hu => absurd hu (notMem_empty u)⟩
  · rintro ⟨v, hv⟩
    have hvS : v ∈ S := hv
    have hcol : ∃ c : V → Fin q, ColorsOn G (S.erase v) c := by
      by_contra hno
      have h1 := hmin (S.erase v) (mem_filter.2 ⟨mem_univ _, hno⟩)
      have h2 := card_erase_lt_of_mem hvS
      omega
    obtain ⟨c, hc⟩ := hcol
    have hdeg : q ≤ #{w ∈ S | G.Adj v w} := by
      by_contra hlt
      exact hS' (extend_coloring G hc (not_le.1 hlt))
    have himg : Subtype.val '' ((G.induce (S : Set V)).neighborSet ⟨v, hv⟩) =
        (({w ∈ S | G.Adj v w} : Finset V) : Set V) := by
      ext w
      simp [and_comm]
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]
    exact hdeg

/-- Passing to an induced subgraph does not decrease the (extended) girth. -/
theorem egirth_le_egirth_induce (G : SimpleGraph V) (S : Set V) :
    G.egirth ≤ (G.induce S).egirth :=
  SimpleGraph.IsContained.egirth_le ⟨(SimpleGraph.Embedding.induce S).toCopy⟩

/-- An induced subgraph on a finset has at most as many vertices as the whole graph. -/
theorem card_core_le [Fintype V] (S : Finset V) :
    Nat.card (S : Set V) ≤ Fintype.card V := by
  simpa using S.card_le_univ

end GirthBounds
