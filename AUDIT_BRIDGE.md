# Audit bridge: GirthBounds (Erdős Problem 626, partial)

**Scope.** Upper bounds for `g k n` and `h m n`, for every `n`. The problem asks whether limits exist; that is
**not** resolved here. The mathematics is classical (Erdős 1959, Moore-type counting). No novelty and no new
asymptotic constant is claimed. Formal Conjectures already links external Lean proofs for `erdos_upper` and `h_upper_odd`;
we did not inspect or use them, so we claim no priority.

**No Python certificate fields: no Python verifier or numerical certificate is used.**

## Theorem-to-mathematics table

All names are in namespace `GirthBounds`. "Girth > m" means `(m : ℕ∞) < G.egirth` (Mathlib; `⊤` if acyclic).

| Lean theorem | Module | Mathematical statement | Status |
|---|---|---|---|
| `exists_chromatic_core` | Core | not q-colorable, q ≥ 1 ⇒ nonempty S, G[S] not q-colorable, all degrees in G[S] ≥ q | unconditional |
| `egirth_le_egirth_induce` | Core | girth(G) ≤ girth(G[S]) | unconditional |
| `exists_cycle_of_fork` | Moore | distinct neighbors a, b of x joined by a walk of length ℓ avoiding x ⇒ cycle through x of length ≤ ℓ+2 | unconditional |
| `moore_bound_sum` | Moore | min degree ≥ d, girth > 2r ⇒ 1 + d Σ_{i<r} (d−1)^i ≤ \|V\| | unconditional |
| `moore_bound`, `moore_bound_of_no_short_cycle` | Moore | same hypotheses ⇒ (d−1)^r ≤ \|V\| | unconditional |
| `moore_bound_edge` | Moore | min degree ≥ d ≥ 1, girth > 2r+1 ⇒ 2(d−1)^r ≤ \|V\| | unconditional |
| `girth_le_of_pow_le`, `girth_div_log_le_of_pow_le` | Logarithmic | b^⌊(g−1)/2⌋ ≤ n ⇒ g ≤ 2 log n/log b + 2, and the form divided by log n | arithmetic lemma (the power inequality is a hypothesis) |
| `girth_le_of_chromaticNumber` | Extremal | χ(G)=k ≥ 4, girth ≥ γ ≥ 1 ⇒ γ ≤ 2 log\|V\|/log(k−2) + 2, and normalized form | unconditional |
| `g_le_refined` | Extremal | g_k(n) ≤ 2 log n/log(k−2) + max(0, 1 − 2 log 2/log(k−2)), k ≥ 4, all n | unconditional |
| `g_le`, `erdos_upper` | Extremal | g_k(n) ≤ 2 log n/log(k−2) + 1; `erdos_upper` has the Formal Conjectures statement | unconditional |
| `g_le_of_le_six` | Extremal | k = 4, 5, 6: g_k(n) ≤ 2 log n/log(k−2) | unconditional |
| `limit_le` | Extremal | if g_k(n)/log n → L then L ≤ 2/log(k−2) | **conditional on the limit existing** |
| `limsup_div_le_of_eventually_le_mul_add` | Extremal | any nontrivial filter: b → ∞, eventually f ≥ 0 and f ≤ A·b + C ⇒ limsup f/b ≤ A | unconditional, generic |
| `liminf_limsup_div_bounds` | Extremal | same hypotheses ⇒ 0 ≤ liminf f/b ≤ limsup f/b ≤ A | unconditional, generic |
| `limsup_g_div_log_le` | Extremal | k ≥ 4: limsup g_k(n)/log n ≤ 2/log(k−2) | unconditional |
| `g_div_log_bounds` | Extremal | k ≥ 4: 0 ≤ liminf ≤ limsup ≤ 2/log(k−2) for g_k(n)/log n | unconditional |
| `log_h_div_log_bounds` | Peeling | m odd: 0 ≤ liminf ≤ limsup ≤ 2/(m+1) for log h^(m)(n)/log n | unconditional |
| `h_two_mul_le` | Extremal | h^(2r)(n) ≤ n^(1/r) + 2, r ≥ 1 | unconditional |
| `colorable_of_peeling` | Peeling | girth > 2t+1, q ≥ 2 ⇒ χ ≤ q + ⌊\|V\|/(q−1)^t⌋ | unconditional |
| `h_two_mul_add_one_le` | Peeling | h^(2t+1)(n) ≤ 2 n^(1/(t+1)) + 2 | unconditional |
| `h_upper_odd` | Peeling | odd m, ε>0: eventually h^(m)(n) ≤ n^(2/(m+1)+ε); the Formal Conjectures statement | unconditional |
| `h_upper_even` | Peeling | even m ≥ 2, ε>0: eventually h^(m)(n) ≤ n^(2/m+ε); only the known upper half of `h_even_conjecture` | unconditional |

## Chain from the definition to `erdos_upper`

1. `g` is the text of `Erdos626.g`: sSup of m such that some graph on `Fin n` has χ = k and girth > m.
2. χ = k ⇒ not (k−1)-colorable (`not_colorable_pred`) ⇒ core with min degree ≥ k−1 (`exists_chromatic_core`).
3. The core inherits girth > m (`egirth_le_egirth_induce`) and has ≤ n vertices (`card_core_le`).
4. Moore with d = k−1, r = ⌊m/2⌋: (k−2)^⌊m/2⌋ ≤ n (`pow_le_card_of_chromaticNumber`).
5. Take logarithms, using m ≤ 2⌊m/2⌋+1 (`le_of_pow_half_le`, `le_of_pow_half_le_of_odd`).
6. Pass to the supremum, including the empty-set case (`natCast_sSup_le`).

## Chain to the limsup bound

1. `g_le`: g_k(n) ≤ A·log n + 1 with A = 2/log(k−2), for all n.
2. `tendsto_log_natCast_atTop`: log n → ∞, so log n > 0 eventually (division at n = 0, 1 is never used).
3. `eventually_div_le_add_div`: eventually f/b ≤ A + C/b.
4. Mathlib's `limsup` on ℝ is a conditionally complete one, so boundedness matters. The normalized sequence is eventually
   ≥ 0 (`eventually_div_nonneg`) and bounded above (`isBoundedUnder_div`); hence limsup and liminf are the genuine ones.
5. A + C/b → A, and limsup is monotone (`limsup_div_le_of_eventually_le_mul_add`).

None of this shows that a limit exists: liminf = limsup is not proved.

## External Theorems Ledger

| Paper (Authors, Year, ID) | Exact Numbered Statement | Required Parameter Range | Our Instantiated Parameters |
|---|---|---|---|
| none | Zero external theorems used: 100% elementary / Lean 4 | n/a | n/a |

Mathlib dependency (kernel-checked, not an assumption): v4.37.1, rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
Walks/paths/cycles, `egirth`, `edist`, coloring, double counting, real `log` and `rpow` come from it.

## Verification actually performed

- Cold `lake build` of a fresh copy of these sources (no prior project build output, existing Mathlib cache reused): exit 0.
  Source hashes of the copy and of this release were compared and are equal.
- `#print axioms` on all 60 declarations: only `propext`, `Classical.choice`, `Quot.sound`.
- Source scan for sorry, admit, native_decide, custom axioms, unsafe and similar: 0 hits.
- The formal-conjectures package was not imported; `g` and `h` were compared with its file as text, and the statements of
  `erdos_upper` and `h_upper_odd` were re-elaborated from its text against our definitions.
- Remaining build warnings only concern Lean's optional `module` header.

## Not proved

Existence of either limit; positivity of the liminf (only ≥ 0 is shown); Kostochka's lower bound; Erdős's lower bound for h; the lower half of the even conjecture.
