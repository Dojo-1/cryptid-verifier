# E95 — arrival-versus-return audit after E88/E94

**Status H until pinned link/CI and theorem inventory pass.**
No new raw-machine dynamics or nonhalting inference is claimed.

## Frozen and verified predecessors

E88 and E94 prove a first blank-left-C **arrival**, for all positive
physical widths M=m+1, all u,v and arbitrary symbolic right exterior R:

- G1: `214 + 6M + 2u + 4v` raw transitions.
- G3: `268 + 6M + 2u + 2v` raw transitions.

Each has an exact terminal witness and excludes earlier blank-left C.
Both theorem statements and standard-axiom Lean trust checks were
verified and merged via PR #82 and #88, respectively.

## The structural gap

The common source constructor is

```lean
widthFourCutSource u v S =
  Cfg.headRight C (((10)^2) ++ base u v) (0111 ++ S)
```

The left-nearest bit is exactly 1 for every u,v,S. Hence the source
cannot satisfy `E76BlankLeftC`, which requires a `headRight C
default Z` state with blank left. Its first-hit endpoint CAN satisfy
that predicate. The two configurations therefore lie in different
typed sections. The exact endpoint is **not** an E60 source by simple
substitution or zero-time identity.

E95 proves this negative boundary for all u,v,S,Z, and re-exposes
E88/E94 through `E95FirstHitBlankLeftC` — an explicit predicate
requiring existence at T and impossibility at every t<T.

## What this does not prove or disprove

The no-zero-step-reentry theorem does **not** forbid positive-time
transport from a first-hit endpoint back into a guarded E60 source.
It also cannot establish that the designated blank-tape orbit enters
the E60 source family, or that the family is closed under future
dynamics. An honest re-entry proof must provide `ReachesIn target k`
for k>0 with complete full-tape frames and the actual right suffix;
it may involve broader stack/grammar states.

The separately verified blank-tape macro orbit reaches
`S(a,2,7,3)` with a about `2.04 × 10^295` via 1,251 formal
macro transitions. That theorem is **finite reachability**, not
an E60 source-membership theorem and not an infinite orbit.

## Adversarial controls / future target

- Negative control: suppose endpoint equals an E60 source; the left
  head would be 0=1, impossible. The proof uses a literal tape bit.
- Representation attack: do not identify C-control with blank-left C.
  Directed-head and half-tape conventions must remain explicit.
- Same-source verification correlation: all Lean theorems use the
  same pinned machine semantics. Source independence is not asserted.
- A bounded, falsifiable next target is a **positive-time** re-entry
  lemma for one precisely supplied terminal word and one proposed
  guarded E60 source. Kill on left/right tape mismatch, read-guard
  escape, or an attempted universalization from a finite trace.
- Stop after E95's semantic correction and a clearly stated open
  re-entry obligation; do not generate unbounded speculative
  transition hierarchies.

Evidence tags: E88/E94 = P (exact scoped Lean theorems);
E95 = H until its CI; finite raw oracle campaigns = M;
direct post-hit closure, blank-orbit recurrence and nonhalting = H.
