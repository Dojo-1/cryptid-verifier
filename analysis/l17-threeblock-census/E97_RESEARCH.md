# E97 — exact C0/0111 first positive-time section return

**Evidence H until pinned six-job Lean CI, manual statement review
and standard-axiom trust audit.**

## Preregistered statement

From a true blank-left C section state whose head reads the
four-bit guard `0111` with arbitrary unread right tail R, the
six-state machine performs exactly 27 raw transitions and arrives
at blank-left C again. The full terminal right tape is
`01010101010 ++ R`. Its head moves seven cells to the left.
No other blank-left C occurs at any raw time `0 < t < 27`.

The head visits C at clocks 0, 23, 27. At t=23 the first left
bit is 1, preventing a premature blank-left section hit.

## Evidence chain

- 28 machine-exact full `ReachesIn` configurations are generated
  as symbolic `ListBlank` statements with `R` uninterpreted.
- Every individual one-step transition uses `l17_exact_steps`;
  global certificates follow by `ReachesIn.trans`.
- The deterministic single-state witness identifies each reachable
  t-state and rules out blank-left C for t=1..26.
- Separate direct Python interpretation of the literal table
  located the read positions in [-7,3] relative to the starting
  head; R starts at +4 and is never accessed in this interval.
- A negative control changes the guard to `0110` with blank
  tail; it does not yield this section endpoint at t=27.
  Thus 0111 is a load-bearing guard.

## Relation to E95/E96

E95 distinguishes E60 first-arrival from genuine section return.
E96 then proves a 2-step true section return when the first-arrival
terminal head reads 1, producing the right prefix `011`.
Both E71 G1/G3 output tails begin 1, making the new four-bit
guard `0111`. Exact composition to a THIRD blank-left-C hit at
raw T+29 is a future proof target, *not part of E97*.

The E97 source already satisfies `E76BlankLeftC` at t=0, so
`E80NoBlankLeftCBefore source 27` would be false. The proper
bound is strictly positive t in 1..26.

## Kill and stop rules

Reject if a symbolic R cell gets read, the head/tape orientation
differs from Lean's `Cfg.headRight`, the C23 witness fails, the
wrong 27-step endpoint appears, or the statement uses E80 at t=0.
Do not infer a 27-step periodic cycle: the terminal right head
reads 0 with a different guard (`0101...`).

This is a fixed guarded section operation, not a closed grammar
or evidence that the actual blank-tape orbit visits its source.
