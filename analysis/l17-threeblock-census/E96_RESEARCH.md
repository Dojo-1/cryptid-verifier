# E96 — the next two blank-left-C section visits after E88/E94

**Status H until pinned six-job Lean CI and standard-axiom trust
audit complete.** E96 is stacked on E95 first-hit scope correction.

## Hypothesis and exact claims

The G1 and G3 first-hit output words from E71 each begin with at
least one 1, independently of m,u,v and the entire right suffix R.
For every blank-left C source reading 1, the literal L17 transition
table takes the exact two-step path

    C [1 R] -> B [0 1 R] -> C [0 1 1 R]

with blank left tape at both C states. This is a true positive-time
section return, unlike the E60 guarded C source -> blank-left C
first hit. Step one is B, so the first strictly positive section
return is exactly two raw steps.

The generic `e96_first_hit_followed_by_two_step_return` theorem
takes any proven first hit at T whose terminal right word starts 1.
It proves a second blank-left C visit at T+2, and any visit at
t<T+2 must have occurred at exactly T.

Specializing to E71/E88/E94 gives the following exact second-hit
clocks for physical width M=m+1>=1:

  G1: 216 + 6M + 2u + 4v.
  G3: 270 + 6M + 2u + 2v.

These are raw-machine clocks measured from the E60 source, not a
claim about an infinite iteration.

## Load-bearing negative control

The second C state reads **0**, not 1. Therefore the next
transition is governed by C0, not by the C1 two-step rule. This
prevents incorrectly iterating the same two-step theorem into an
infinite loop. A future result must analyze the C0 branch and
the generated 011 prefix as a distinct typed section.

## Independent finite probe (model-based M evidence)

A separate literal-table Python interpreter generated 64 fixed
test cases: G1/G3, m,u,v in {0,1}, four R patterns. All 64
reproduced the exact E71 first-hit clock and full output tape.
In all 64 the next positive-time blank-left C was exactly two
transitions later, with no intermediate visit or halt.

Those 64 cases share the same supplied machine table and are
**correlated** with the Lean specification. They corroborate the
encoding and clock only, not the universal theorem. The proof
must come from Lean. No claim is made that the 64 trajectories
ever reach another E60 source at positive time.

## Stop / kill

Stop at the second section visit: any further claim must certify
the C0 continuation, head/tape orientation, and a complete
right-word parse. Kill on an unsolved Lean goal, sorryAx, a wrong
011 output word, loss of arbitrary R, or an erroneous claim
that two-step re-entry implies an infinite periodic orbit.
