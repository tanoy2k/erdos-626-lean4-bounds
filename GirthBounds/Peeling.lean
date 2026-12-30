import GirthBounds.Extremal

/-!
# Peeling independent layers: the upper bounds for `h`

If there is no cycle of length `≤ 2 * t + 1`, every distance layer of radius `t` is independent.
Combined with the chromatic core this gives large independent sets, which are removed one at a time
as color classes. The result is `h (2 * t + 1) n ≤ 2 * n ^ (1 / (t + 1)) + 2`.
-/

namespace GirthBounds

open Filter Finset SimpleGraph

variable {V : Type*}

/-- Without cycles of length `≤ 2 * t + 1`, the distance layer of radius `t` is independent. -/
theorem not_adj_of_mem_layer [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (hg : ((2 * t + 1 : ℕ) : ℕ∞) < G.egirth) {u x y : V} (hx : x ∈ layer G u t)
    (hy : y ∈ layer G u t) : ¬ G.Adj x y := by
  intro hxy
  rw [mem_layer, edist_comm] at hx hy
  exact edist_ne_of_adj hg hxy le_rfl u hx hy

/-- A finite graph that is not `q`-colorable and has no cycle of length `≤ 2 * t + 1` has an
independent set of size at least `(q - 1) ^ t`. -/
theorem exists_large_indep [Fintype V] (G : SimpleGraph V) {q t : ℕ} (hq : 0 < q)
    (hG : ¬ G.Colorable q) (hg : ((2 * t + 1 : ℕ) : ℕ∞) < G.egirth) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ (q - 1) ^ t ≤ #I := by
  classical
  obtain ⟨S, ⟨u, hu⟩, -, hdeg⟩ := exists_chromatic_core G hq hG
  have hd : ∀ v : (S : Set V), q ≤ (G.induce (S : Set V)).degree v := by
    intro v
    have h := hdeg v
    rwa [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at h
  have hgS := hg.trans_le (egirth_le_egirth_induce G (S : Set V))
  refine ⟨(layer (G.induce (S : Set V)) ⟨u, hu⟩ t).map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact not_adj_of_mem_layer hgS hx' hy' hxy
  · rw [card_map]
    exact pow_le_card_layer hd (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ _) hgS) _

/-- Peeling: every finite vertex set `T` can be properly colored with `q + #T / (q - 1) ^ t`
colors. -/
theorem exists_peeling_coloring (G : SimpleGraph V) {q t : ℕ} (hq : 2 ≤ q)
    (hg : ((2 * t + 1 : ℕ) : ℕ∞) < G.egirth) (T : Finset V) :
    ∃ c : V → ℕ, (∀ x ∈ T, c x < q + #T / (q - 1) ^ t) ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y := by
  classical
  have hs : 0 < (q - 1) ^ t := Nat.pow_pos (by omega)
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hT : (G.induce (T : Set V)).Colorable q
    · obtain ⟨c, hc⟩ := (induce_colorable_iff G T (by omega)).1 hT
      exact ⟨fun x => c x, fun x _ => (c x).2.trans_le (Nat.le_add_right _ _),
        fun x hx y hy hxy h => hc x hx y hy hxy (Fin.ext h)⟩
    · obtain ⟨I', hI', hcard⟩ := exists_large_indep (G.induce (T : Set V)) (by omega) hT
        (hg.trans_le (egirth_le_egirth_induce G (T : Set V)))
      set I : Finset V := I'.map (Function.Embedding.subtype _) with hIdef
      have hIT : I ⊆ T := by
        intro x hx
        rw [hIdef, Finset.mem_map] at hx
        obtain ⟨x', -, rfl⟩ := hx
        exact x'.2
      have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
        intro x hx y hy hxy
        rw [hIdef, Finset.mem_map] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact hI' x' hx' y' hy' hxy
      have hIcard : (q - 1) ^ t ≤ #I := by rwa [hIdef, card_map]
      have hsd := card_sdiff_add_card_eq_card hIT
      obtain ⟨c, hc1, hc2⟩ := ih (T \ I) (by
        refine ⟨sdiff_subset, fun hsub => ?_⟩
        have := card_le_card hsub
        omega)
      have hdiv : #(T \ I) / (q - 1) ^ t + 1 ≤ #T / (q - 1) ^ t := by
        rw [← Nat.add_div_right _ hs]
        exact Nat.div_le_div_right (by omega)
      refine ⟨fun x => if x ∈ I then q + #(T \ I) / (q - 1) ^ t else c x, ?_, ?_⟩
      · intro x hx
        by_cases hxI : x ∈ I
        · simp only [hxI, ite_true]
          omega
        · simp only [hxI, ite_false]
          have := hc1 x (mem_sdiff.2 ⟨hx, hxI⟩)
          omega
      · intro x hx y hy hxy
        by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
        · exact absurd hxy (hIind x hxI y hyI)
        · simp only [hxI, hyI, ite_true, ite_false]
          exact (hc1 y (mem_sdiff.2 ⟨hy, hyI⟩)).ne'
        · simp only [hxI, hyI, ite_true, ite_false]
          exact (hc1 x (mem_sdiff.2 ⟨hx, hxI⟩)).ne
        · simp only [hxI, hyI, ite_false]
          exact hc2 x (mem_sdiff.2 ⟨hx, hxI⟩) y (mem_sdiff.2 ⟨hy, hyI⟩) hxy

/-- **Peeling bound.** A finite graph without cycles of length `≤ 2 * t + 1` is colorable with
`q + |V| / (q - 1) ^ t` colors, for every `q ≥ 2`. -/
theorem colorable_of_peeling [Fintype V] (G : SimpleGraph V) {q t : ℕ} (hq : 2 ≤ q)
    (hg : ((2 * t + 1 : ℕ) : ℕ∞) < G.egirth) :
    G.Colorable (q + Fintype.card V / (q - 1) ^ t) := by
  obtain ⟨c, hc1, hc2⟩ := exists_peeling_coloring G hq hg univ
  exact ⟨SimpleGraph.Coloring.mk (fun x => (⟨c x, hc1 x (mem_univ _)⟩ : Fin _))
    (fun {x y} hxy h => hc2 x (mem_univ _) y (mem_univ _) hxy (Fin.ext_iff.1 h))⟩

/-- **Finite upper bound for `h`, odd case**, for every `t` and `n`:
`h (2 * t + 1) n ≤ 2 * n ^ (1 / (t + 1)) + 2`. -/
theorem h_two_mul_add_one_le (t n : ℕ) :
    (h (2 * t + 1) n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / ((t : ℝ) + 1)) + 2 := by
  apply natCast_sSup_le
  · positivity
  · rintro c ⟨G, hg, hG⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 := G.chromaticNumber_le_card
      rw [hG, Fintype.card_fin] at h1
      have h2 : c ≤ 0 := by exact_mod_cast h1
      have h3 : (c : ℝ) ≤ 0 := by exact_mod_cast h2
      have h4 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ (1 / ((t : ℝ) + 1)) := by positivity
      linarith
    · set x : ℝ := (n : ℝ) ^ (1 / ((t : ℝ) + 1)) with hx
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
      have hxpow : x ^ (t + 1) = n := by
        rw [hx, one_div, show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
      have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
      have h1 := (colorable_of_peeling G (q := ⌈x⌉₊ + 1) (by omega) hg).chromaticNumber_le
      rw [hG, Fintype.card_fin, Nat.add_sub_cancel] at h1
      have h2 : c ≤ ⌈x⌉₊ + 1 + n / ⌈x⌉₊ ^ t := by exact_mod_cast h1
      have h3 : (c : ℝ) ≤ (⌈x⌉₊ : ℝ) + 1 + ((n / ⌈x⌉₊ ^ t : ℕ) : ℝ) := by exact_mod_cast h2
      have h4 : ((n / ⌈x⌉₊ ^ t : ℕ) : ℝ) ≤ x := by
        refine Nat.cast_div_le.trans ?_
        have h5 : x ^ t ≤ (⌈x⌉₊ : ℝ) ^ t := pow_le_pow_left₀ (by linarith) (Nat.le_ceil x) t
        have h6 : 0 < x ^ t := by positivity
        rw [Nat.cast_pow, div_le_iff₀ (h6.trans_le h5), ← hxpow, pow_succ']
        exact mul_le_mul_of_nonneg_left h5 (by linarith)
      have h7 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
      linarith

/-- For `ε > 0`, the bound `2 * n ^ a + 2` is eventually at most `n ^ (a + ε)`. -/
theorem eventually_two_mul_rpow_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a + 2 ≤ (n : ℝ) ^ (a + ε) := by
  have h1 := ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 : ℝ)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow hn2 ha
  have h3 : (4 : ℝ) ≤ (n : ℝ) ^ ε := hn
  rw [Real.rpow_add (by linarith)]
  nlinarith

/-- The exact statement of `Erdos626.erdos_626.variants.h_upper_odd` in Formal Conjectures. -/
theorem h_upper_odd :
    ∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε) := by
  rintro m ⟨t, rfl⟩ ε hε
  have ha : 2 / (((2 * t + 1 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  rw [ha]
  filter_upwards [eventually_two_mul_rpow_le (a := 1 / ((t : ℝ) + 1)) (by positivity) hε] with n hn
  exact (h_two_mul_add_one_le t n).trans hn

/-- The (known) upper half of `Erdos626.erdos_626.variants.h_even_conjecture`; the lower half
is open and not addressed. -/
theorem h_upper_even :
    ∀ m : ℕ, Even m → 2 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (h m n : ℝ) ≤ (n : ℝ) ^ (2 / (m : ℝ) + ε) := by
  intro m hm hm2 ε hε
  obtain ⟨r, rfl⟩ := hm.two_dvd
  have hr : 1 ≤ r := by omega
  have ha : 2 / ((2 * r : ℕ) : ℝ) = 1 / (r : ℝ) := by
    have : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    push_cast
    field_simp
  rw [ha]
  filter_upwards [eventually_two_mul_rpow_le (a := 1 / (r : ℝ)) (by positivity) hε] with n hn
  have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by positivity
  linarith [h_two_mul_le hr n]

/-- **Unconditional accumulation interval** for `log (h m n) / log n`, `m` odd:
`0 ≤ liminf ≤ limsup ≤ 2 / (m + 1)`. This does not show that the limit exists. -/
theorem log_h_div_log_bounds {m : ℕ} (hm : Odd m) :
    0 ≤ liminf (fun n : ℕ => Real.log (h m n : ℝ) / Real.log n) atTop ∧
      liminf (fun n : ℕ => Real.log (h m n : ℝ) / Real.log n) atTop ≤
        limsup (fun n : ℕ => Real.log (h m n : ℝ) / Real.log n) atTop ∧
      limsup (fun n : ℕ => Real.log (h m n : ℝ) / Real.log n) atTop ≤ 2 / ((m : ℝ) + 1) := by
  obtain ⟨t, rfl⟩ := hm
  have ha : 2 / (((2 * t + 1 : ℕ) : ℝ) + 1) = 1 / ((t : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  rw [ha]
  refine liminf_limsup_div_bounds (C := Real.log 4) tendsto_log_natCast_atTop
    (Eventually.of_forall fun _ => Real.log_natCast_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 1 ≤ (n : ℝ) ^ (1 / ((t : ℝ) + 1)) := Real.one_le_rpow hn1 (by positivity)
  have h2 := h_two_mul_add_one_le t n
  have h3 : Real.log (4 * (n : ℝ) ^ (1 / ((t : ℝ) + 1))) =
      1 / ((t : ℝ) + 1) * Real.log n + Real.log 4 := by
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hn0, add_comm]
  rw [← h3]
  rcases Nat.eq_zero_or_pos (h (2 * t + 1) n) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by exact_mod_cast h0) (by linarith)

end GirthBounds
