import GirthBounds.Core
import GirthBounds.Moore
import GirthBounds.Logarithmic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Girth of `k`-chromatic graphs and the extremal functions of Erdős Problem 626

`g` and `h` are copied verbatim from the Formal Conjectures statement of Erdős Problem 626.
We prove finite upper bounds, valid for every `n`, for both. Existence of the limits asked for in the
problem is *not* addressed.
-/

namespace GirthBounds

open Filter SimpleGraph
open scoped Topology

variable {V : Type*}

/-- **Chromatic Moore bound.** If `G` is not `q`-colorable (`q ≥ 1`) and has no cycle of length
`≤ m`, then `(q - 1) ^ (m / 2) ≤ |V|`, with an additional factor `2` when `m` is odd. -/
theorem chromatic_moore [Fintype V] (G : SimpleGraph V) {q m : ℕ} (hq : 0 < q)
    (hG : ¬ G.Colorable q) (hg : (m : ℕ∞) < G.egirth) :
    (q - 1) ^ (m / 2) ≤ Fintype.card V ∧
      (m % 2 = 1 → 2 * (q - 1) ^ (m / 2) ≤ Fintype.card V) := by
  classical
  obtain ⟨S, hSne, -, hdeg⟩ := exists_chromatic_core G hq hG
  have : Nonempty (S : Set V) := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨⟨x, hx⟩⟩
  have hd : ∀ v : (S : Set V), q ≤ (G.induce (S : Set V)).degree v := by
    intro v
    have h := hdeg v
    rwa [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at h
  have hgS := hg.trans_le (egirth_le_egirth_induce G (S : Set V))
  have hcard : Fintype.card (S : Set V) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact card_core_le S
  refine ⟨(moore_bound hd (lt_of_le_of_lt ?_ hgS)).trans hcard, fun hm =>
    (moore_bound_edge hq hd (lt_of_le_of_lt ?_ hgS)).trans hcard⟩
  · exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  · exact_mod_cast (by omega : 2 * (m / 2) + 1 ≤ m)

/-- A graph with chromatic number `k ≥ 1` is not `(k - 1)`-colorable. -/
theorem not_colorable_pred {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : G.chromaticNumber = k) : ¬ G.Colorable (k - 1) := by
  intro hc
  have h1 := hc.chromaticNumber_le
  rw [h] at h1
  have h2 : k ≤ k - 1 := by exact_mod_cast h1
  omega

/-- **Individual-graph bound.** A finite graph with chromatic number `k ≥ 4` and no cycle of length
`≤ m` satisfies `(k - 2) ^ ⌊m / 2⌋ ≤ |V|`, and `2 * (k - 2) ^ ⌊m / 2⌋ ≤ |V|` if `m` is odd. -/
theorem pow_le_card_of_chromaticNumber [Fintype V] (G : SimpleGraph V) {k m : ℕ} (hk : 4 ≤ k)
    (hG : G.chromaticNumber = k) (hg : (m : ℕ∞) < G.egirth) :
    (k - 2) ^ (m / 2) ≤ Fintype.card V ∧
      (m % 2 = 1 → 2 * (k - 2) ^ (m / 2) ≤ Fintype.card V) := by
  have h := chromatic_moore G (q := k - 1) (by omega) (not_colorable_pred (by omega) hG) hg
  rwa [show k - 1 - 1 = k - 2 by omega] at h

/-- **Girth bound for an individual graph.** If a finite graph with chromatic number `k ≥ 4` has no
cycle shorter than `γ ≥ 1`, then `γ ≤ 2 log |V| / log (k - 2) + 2`, and the normalized version. -/
theorem girth_le_of_chromaticNumber [Fintype V] (G : SimpleGraph V) {k γ : ℕ} (hk : 4 ≤ k)
    (hG : G.chromaticNumber = k) (hγ : 1 ≤ γ) (hg : (γ : ℕ∞) ≤ G.egirth) :
    (γ : ℝ) ≤ 2 * Real.log (Fintype.card V) / Real.log ((k : ℝ) - 2) + 2 ∧
      (γ : ℝ) / Real.log (Fintype.card V) ≤
        2 / Real.log ((k : ℝ) - 2) + 2 / Real.log (Fintype.card V) := by
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h1 := (pow_le_card_of_chromaticNumber G (m := γ - 1) hk hG (lt_of_lt_of_le
    (by exact_mod_cast (by omega : γ - 1 < γ)) hg)).1
  have hn : 2 ≤ Fintype.card V := by
    have h2 := G.chromaticNumber_le_card
    rw [hG] at h2
    have h3 : k ≤ Fintype.card V := by exact_mod_cast h2
    omega
  rw [← hcast]
  exact ⟨girth_le_of_pow_le (by omega) h1, girth_div_log_le_of_pow_le (by omega) hn h1⟩

/-! ### Comparison lemmas for normalized growth -/

section Growth

variable {ι : Type*} {l : Filter ι} {f b : ι → ℝ} {A C : ℝ}

/-- If `f ≤ A * b + C` eventually and `b → ∞`, then eventually `f / b ≤ A + C / b`. -/
theorem eventually_div_le_add_div (hb : Tendsto b l atTop) (hfb : ∀ᶠ i in l, f i ≤ A * b i + C) :
    ∀ᶠ i in l, f i / b i ≤ A + C / b i := by
  filter_upwards [hb.eventually (eventually_gt_atTop 0), hfb] with i hbi hfi
  calc f i / b i ≤ (A * b i + C) / b i := div_le_div_of_nonneg_right hfi hbi.le
    _ = A + C / b i := by rw [add_div, mul_div_cancel_right₀ _ hbi.ne']

/-- Under the same hypotheses `f / b` is eventually bounded above. -/
theorem isBoundedUnder_div (hb : Tendsto b l atTop) (hfb : ∀ᶠ i in l, f i ≤ A * b i + C) :
    l.IsBoundedUnder (· ≤ ·) fun i => f i / b i := by
  refine ⟨A + 1, eventually_map.2 ?_⟩
  have hC : Tendsto (fun i => C / b i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  filter_upwards [eventually_div_le_add_div hb hfb, hC.eventually (gt_mem_nhds one_pos)]
    with i h1 h2
  linarith

/-- If `f ≥ 0` eventually and `b → ∞`, then eventually `f / b ≥ 0`. -/
theorem eventually_div_nonneg (hb : Tendsto b l atTop) (hf : ∀ᶠ i in l, 0 ≤ f i) :
    ∀ᶠ i in l, 0 ≤ f i / b i := by
  filter_upwards [hb.eventually (eventually_gt_atTop 0), hf] with i hbi hfi
  exact div_nonneg hfi hbi.le

/-- **Limsup comparison.** Along any nontrivial filter, if `b → ∞`, `f ≥ 0` eventually and
`f ≤ A * b + C` eventually, then `limsup (f / b) ≤ A`. -/
theorem limsup_div_le_of_eventually_le_mul_add [l.NeBot] (hb : Tendsto b l atTop)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hfb : ∀ᶠ i in l, f i ≤ A * b i + C) :
    limsup (fun i => f i / b i) l ≤ A := by
  have hv : Tendsto (fun i => A + C / b i) l (𝓝 A) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hb)
  calc limsup (fun i => f i / b i) l ≤ limsup (fun i => A + C / b i) l :=
        limsup_le_limsup (eventually_div_le_add_div hb hfb)
          (isCoboundedUnder_le_of_eventually_le l (eventually_div_nonneg hb hf))
          hv.isBoundedUnder_le
    _ = A := hv.limsup_eq

/-- **Accumulation interval.** Under the same hypotheses,
`0 ≤ liminf (f / b) ≤ limsup (f / b) ≤ A`. -/
theorem liminf_limsup_div_bounds [l.NeBot] (hb : Tendsto b l atTop)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hfb : ∀ᶠ i in l, f i ≤ A * b i + C) :
    0 ≤ liminf (fun i => f i / b i) l ∧
      liminf (fun i => f i / b i) l ≤ limsup (fun i => f i / b i) l ∧
      limsup (fun i => f i / b i) l ≤ A := by
  have hnn := eventually_div_nonneg hb hf
  have hbd := isBoundedUnder_div hb hfb
  exact ⟨le_liminf_of_le hbd.isCoboundedUnder_ge hnn, liminf_le_limsup hbd ⟨0, hnn⟩,
    limsup_div_le_of_eventually_le_mul_add hb hf hfb⟩

/-- `log n → ∞` along the natural numbers. -/
theorem tendsto_log_natCast_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

end Growth

/-! ### The extremal functions -/

/-- `g k n` is the largest `m` such that some graph on `n` vertices has chromatic number
exactly `k` and girth `> m`. (Verbatim from Formal Conjectures, `Erdos626.g`.) -/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.chromaticNumber = k ∧ (m : ℕ∞) < G.egirth}

/-- `h m n` is the largest chromatic number of a graph on `n` vertices with girth `> m`.
(Verbatim from Formal Conjectures, `Erdos626.h`.) -/
noncomputable def h (m n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧ G.chromaticNumber = c}

/-- A real upper bound `≥ 0` for all members of a set of naturals bounds its `sSup`. -/
theorem natCast_sSup_le {s : Set ℕ} {B : ℝ} (hB : 0 ≤ B) (hs : ∀ m ∈ s, (m : ℝ) ≤ B) :
    ((sSup s : ℕ) : ℝ) ≤ B := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · exact hs _ (Nat.sSup_mem hne ⟨⌊B⌋₊, fun m hm => Nat.le_floor (hs m hm)⟩)

/-- **Refined finite bound**: for all `k ≥ 4` and all `n`,
`g k n ≤ 2 log n / log (k - 2) + max 0 (1 - 2 log 2 / log (k - 2))`. -/
theorem g_le_refined {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    (g k n : ℝ) ≤ 2 * Real.log n / Real.log ((k : ℝ) - 2) +
      max 0 (1 - 2 * Real.log 2 / Real.log ((k : ℝ) - 2)) := by
  have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [← hcast]
  have hb : (1 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k - 2)
  apply natCast_sSup_le
  · have h1 := Real.log_pos hb
    have h2 := Real.log_natCast_nonneg n
    positivity
  · rintro m ⟨G, hG, hg⟩
    have h1 := pow_le_card_of_chromaticNumber G hk hG hg
    rw [Fintype.card_fin] at h1
    exact le_of_pow_half_le_of_odd (by omega) h1.1 h1.2

/-- **Erdős's upper bound**, for every `n`: `g k n ≤ 2 log n / log (k - 2) + 1`. -/
theorem g_le {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    (g k n : ℝ) ≤ 2 * Real.log n / Real.log ((k : ℝ) - 2) + 1 := by
  have hb : (1 : ℝ) < (k : ℝ) - 2 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 : max 0 (1 - 2 * Real.log 2 / Real.log ((k : ℝ) - 2)) ≤ 1 := by
    apply max_le zero_le_one
    have h2 := Real.log_pos hb
    have h3 := Real.log_pos one_lt_two
    have : 0 ≤ 2 * Real.log 2 / Real.log ((k : ℝ) - 2) := by positivity
    linarith
  linarith [g_le_refined hk n]

/-- For `k = 4, 5, 6` the additive constant disappears: `g k n ≤ 2 log n / log (k - 2)`. -/
theorem g_le_of_le_six {k : ℕ} (hk : 4 ≤ k) (hk6 : k ≤ 6) (n : ℕ) :
    (g k n : ℝ) ≤ 2 * Real.log n / Real.log ((k : ℝ) - 2) := by
  have h4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h6 : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
  have hlb : 0 < Real.log ((k : ℝ) - 2) := Real.log_pos (by linarith)
  have hle : Real.log ((k : ℝ) - 2) ≤ 2 * Real.log 2 := by
    have : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [this]
    exact Real.log_le_log (by linarith) (by linarith)
  have h1 : max 0 (1 - 2 * Real.log 2 / Real.log ((k : ℝ) - 2)) = 0 := by
    apply max_eq_left
    have := (one_le_div hlb).2 hle
    linarith
  have h2 := g_le_refined hk n
  rwa [h1, add_zero] at h2

/-- The exact statement of `Erdos626.erdos_626.variants.erdos_upper` in Formal Conjectures. -/
theorem erdos_upper :
    ∀ k : ℕ, 4 ≤ k → ∀ᶠ n : ℕ in atTop,
      (g k n : ℝ) ≤ 2 * Real.log n / Real.log ((k : ℝ) - 2) + 1 :=
  fun _ hk => Eventually.of_forall fun n => g_le hk n

/-- **Conditional on existence of the limit** `L` in Erdős Problem 626, `L ≤ 2 / log (k - 2)`. -/
theorem limit_le {k : ℕ} (hk : 4 ≤ k) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop (𝓝 L)) :
    L ≤ 2 / Real.log ((k : ℝ) - 2) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n : ℕ => 2 / Real.log ((k : ℝ) - 2) + 1 / Real.log (n : ℝ)) atTop
      (𝓝 (2 / Real.log ((k : ℝ) - 2) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
  rw [add_zero] at hR
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rw [div_le_iff₀ hn1]
  refine (g_le hk n).trans (le_of_eq ?_)
  field_simp

/-- **Unconditional accumulation interval** for `g k n / log n`, `k ≥ 4`:
`0 ≤ liminf ≤ limsup ≤ 2 / log (k - 2)`. This does not show that the limit exists. -/
theorem g_div_log_bounds {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ liminf (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop ∧
      liminf (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop ≤
        limsup (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop ∧
      limsup (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop ≤ 2 / Real.log ((k : ℝ) - 2) :=
  liminf_limsup_div_bounds (C := 1) tendsto_log_natCast_atTop
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun n => (g_le hk n).trans (le_of_eq (by ring)))

/-- **Unconditional limsup bound**: `limsup g k n / log n ≤ 2 / log (k - 2)` for `k ≥ 4`. -/
theorem limsup_g_div_log_le {k : ℕ} (hk : 4 ≤ k) :
    limsup (fun n : ℕ => (g k n : ℝ) / Real.log n) atTop ≤ 2 / Real.log ((k : ℝ) - 2) :=
  (g_div_log_bounds hk).2.2

/-- **Upper bound for `h`**: for `r ≥ 1` and all `n`, a graph on `n` vertices with no cycle of
length `≤ 2 * r` has chromatic number at most `n ^ (1 / r) + 2`. -/
theorem h_two_mul_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (h (2 * r) n : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) + 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  apply natCast_sSup_le
  · positivity
  · rintro c ⟨G, hg, hG⟩
    by_cases hc : c ≤ 2
    · have h1 : (c : ℝ) ≤ 2 := by exact_mod_cast hc
      have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by positivity
      linarith
    · have h1 := (chromatic_moore G (q := c - 1) (by omega)
        (not_colorable_pred (by omega) hG) hg).1
      rw [Fintype.card_fin, show c - 1 - 1 = c - 2 by omega,
        Nat.mul_div_cancel_left r (by norm_num)] at h1
      have h2 : ((c - 2 : ℕ) : ℝ) ^ r ≤ n := by exact_mod_cast h1
      have h3 : ((c - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by
        have h4 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / (r : ℝ))
        rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega), ← one_div] at h4
      have h5 : (c : ℝ) = ((c - 2 : ℕ) : ℝ) + 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      linarith

end GirthBounds
