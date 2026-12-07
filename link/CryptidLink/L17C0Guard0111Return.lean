import CryptidLink.L17FirstReturnSafety
import CryptidLink.L17First26CGuard
import CryptidLink.L17r

/-!
E97 — guarded 27-step first POSITIVE blank-left-C section return.

From blank-left C scanning 0111 ++ arbitrary right R, the exact
L17 machine returns to blank-left C after 27 raw steps with
right tape 01010101010 ++ R. This rule is NOT valid for 0110.

The 28 full symbolic configurations (t=0..27) are certified
one raw step at a time. Control C occurs at 0,23,27; the
intermediate t=23 C state has nearest-left bit 1. There
are no blank-left C states at 0<t<27. The time-zero source
is itself blank-left C, so we never claim the false E80
safety interval t<27 (which includes t=0).

The source right-guard 0111 is fully read; all remaining R
is untouched. No global section closure/nonhalting claim follows.
-/

open BusyBeaver BusyBeaver.SixState Turing
namespace CryptidLink.L17

private abbrev E97Bits := ListBlank (Fin 2)
local notation "push" => @ListBlank.append (Fin 2) _

private theorem e97_transfer_nonblank
    {source good actual : Cfg (Fin 2) (Fin 6)} {t : ℕ}
    (hg : ReachesIn target t source good)
    (hn : ¬ E76BlankLeftC good)
    (ha : ReachesIn target t source actual) :
    ¬ E76BlankLeftC actual := by
  have heq : actual = good := Option.some.inj (ha.symm.trans hg)
  simpa [heq] using hn

private theorem e97_noBlank_of_nonC {c : Cfg (Fin 2) (Fin 6)}
    (hn : c.q ≠ some C) : ¬ E76BlankLeftC c := by
  rintro ⟨Z, hz⟩
  apply hn
  rw [hz]
  rfl

private theorem e97_noBlank_of_leftOne {c : Cfg (Fin 2) (Fin 6)}
    (ho : c.tape.left.head = (1 : Fin 2)) :
    ¬ E76BlankLeftC c := by
  rintro ⟨Z, hz⟩
  have h := congrArg
    (fun cfg : Cfg (Fin 2) (Fin 6) => cfg.tape.left.head) hz
  have hzero :
      (Cfg.headRight C (default : E97Bits) Z).tape.left.head =
      (0 : Fin 2) := by rfl
  exact (by decide : (1 : Fin 2) ≠ 0)
    (ho.symm.trans (h.trans hzero))

private theorem e97_at_0 (R : E97Bits) :
    ReachesIn target 0 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) := by
  exact ReachesIn.zero target _

private theorem e97_at_1 (R : E97Bits) :
    ReachesIn target 1 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight D (default : E97Bits) (push [0, 0, 1, 1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R))
      (Cfg.headRight D (default : E97Bits) (push [0, 0, 1, 1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_0 R).trans hstep

private theorem e97_at_2 (R : E97Bits) :
    ReachesIn target 2 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (default : E97Bits) (push [0, 1, 0, 1, 1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight D (default : E97Bits) (push [0, 0, 1, 1, 1] R))
      (Cfg.headRight A (default : E97Bits) (push [0, 1, 0, 1, 1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_1 R).trans hstep

private theorem e97_at_3 (R : E97Bits) :
    ReachesIn target 3 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight B (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (default : E97Bits) (push [0, 1, 0, 1, 1, 1] R))
      (Cfg.headRight B (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_2 R).trans hstep

private theorem e97_at_4 (R : E97Bits) :
    ReachesIn target 4 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight B (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 1, 1] R))
      (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_3 R).trans hstep

private theorem e97_at_5 (R : E97Bits) :
    ReachesIn target 5 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight B (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 1, 1] R))
      (Cfg.headRight B (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_4 R).trans hstep

private theorem e97_at_6 (R : E97Bits) :
    ReachesIn target 6 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight B (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1] R))
      (Cfg.headRight A (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_5 R).trans hstep

private theorem e97_at_7 (R : E97Bits) :
    ReachesIn target 7 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight E (push [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1] R))
      (Cfg.headRight E (push [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_6 R).trans hstep

private theorem e97_at_8 (R : E97Bits) :
    ReachesIn target 8 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight F (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight E (push [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1] R))
      (Cfg.headRight F (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_7 R).trans hstep

private theorem e97_at_9 (R : E97Bits) :
    ReachesIn target 9 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight D (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight F (push [0, 1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0] R))
      (Cfg.headRight D (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_8 R).trans hstep

private theorem e97_at_10 (R : E97Bits) :
    ReachesIn target 10 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight D (push [1, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0] R))
      (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_9 R).trans hstep

private theorem e97_at_11 (R : E97Bits) :
    ReachesIn target 11 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight E (push [0, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 1, 0] R))
      (Cfg.headRight E (push [0, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_10 R).trans hstep

private theorem e97_at_12 (R : E97Bits) :
    ReachesIn target 12 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight F (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight E (push [0, 0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0] R))
      (Cfg.headRight F (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_11 R).trans hstep

private theorem e97_at_13 (R : E97Bits) :
    ReachesIn target 13 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight D (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight F (push [0, 1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0] R))
      (Cfg.headRight D (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_12 R).trans hstep

private theorem e97_at_14 (R : E97Bits) :
    ReachesIn target 14 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (default : E97Bits) (push [1, 1, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight D (push [1, 0, 0, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R))
      (Cfg.headRight A (default : E97Bits) (push [1, 1, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_13 R).trans hstep

private theorem e97_at_15 (R : E97Bits) :
    ReachesIn target 15 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight E (default : E97Bits) (push [1, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (default : E97Bits) (push [1, 1, 1, 0, 1, 0] R))
      (Cfg.headRight E (default : E97Bits) (push [1, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_14 R).trans hstep

private theorem e97_at_16 (R : E97Bits) :
    ReachesIn target 16 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight F (default : E97Bits) (push [0, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight E (default : E97Bits) (push [1, 1, 0, 1, 0] R))
      (Cfg.headRight F (default : E97Bits) (push [0, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_15 R).trans hstep

private theorem e97_at_17 (R : E97Bits) :
    ReachesIn target 17 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight D (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight F (default : E97Bits) (push [0, 0, 1, 0, 1, 0] R))
      (Cfg.headRight D (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_16 R).trans hstep

private theorem e97_at_18 (R : E97Bits) :
    ReachesIn target 18 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (default : E97Bits) (push [0, 1, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight D (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight A (default : E97Bits) (push [0, 1, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_17 R).trans hstep

private theorem e97_at_19 (R : E97Bits) :
    ReachesIn target 19 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight B (push [1, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (default : E97Bits) (push [0, 1, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight B (push [1, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_18 R).trans hstep

private theorem e97_at_20 (R : E97Bits) :
    ReachesIn target 20 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight A (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight B (push [1, 0, 0, 0] (default : E97Bits)) (push [1, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight A (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_19 R).trans hstep

private theorem e97_at_21 (R : E97Bits) :
    ReachesIn target 21 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight E (push [0, 0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight A (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight E (push [0, 0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_20 R).trans hstep

private theorem e97_at_22 (R : E97Bits) :
    ReachesIn target 22 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight B (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight E (push [0, 0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0] R))
      (Cfg.headRight B (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_21 R).trans hstep

private theorem e97_at_23 (R : E97Bits) :
    ReachesIn target 23 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight C (push [1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight B (push [0, 1, 0, 0, 0] (default : E97Bits)) (push [0, 0, 1, 0, 1, 0] R))
      (Cfg.headRight C (push [1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_22 R).trans hstep

private theorem e97_at_24 (R : E97Bits) :
    ReachesIn target 24 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight D (default : E97Bits) (push [1, 0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight C (push [1, 0, 0, 0] (default : E97Bits)) (push [0, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight D (default : E97Bits) (push [1, 0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_23 R).trans hstep

private theorem e97_at_25 (R : E97Bits) :
    ReachesIn target 25 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight E (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight D (default : E97Bits) (push [1, 0, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight E (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_24 R).trans hstep

private theorem e97_at_26 (R : E97Bits) :
    ReachesIn target 26 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight B (default : E97Bits) (push [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight E (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight B (default : E97Bits) (push [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_25 R).trans hstep

private theorem e97_at_27 (R : E97Bits) :
    ReachesIn target 27 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight C (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
  have hstep : ReachesIn target 1
      (Cfg.headRight B (default : E97Bits) (push [0, 0, 1, 0, 1, 0, 1, 0, 1, 0] R))
      (Cfg.headRight C (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) := by
    l17_exact_steps
  set_option maxRecDepth 16384 in
    set_option maxHeartbeats 6000000 in
      exact (e97_at_26 R).trans hstep

/-- Exact guarded C0 0111 path, with every full tape exterior kept. -/
theorem e97_C0_0111_exact27 (R : E97Bits) :
    ReachesIn target 27
      (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R))
      (Cfg.headRight C (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) :=
  e97_at_27 R

/-- This C0 0111 path has its FIRST positive-time blank-left C
visit at raw clock 27. The source at t=0 already lies in the
section, so only 0<t<27 is excluded. -/
theorem e97_C0_0111_first_positive_section_return27
    (R : E97Bits) :
    ReachesIn target 27 (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R)) (Cfg.headRight C (default : E97Bits) (push [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] R)) ∧
    (∀ t : ℕ, 0 < t → t < 27 →
      ∀ Z : E97Bits,
        ¬ ReachesIn target t (Cfg.headRight C (default : E97Bits) (push [0, 1, 1, 1] R))
          (Cfg.headRight C default Z)) := by
  constructor
  · exact e97_C0_0111_exact27 R
  · intro t hpositive hbefore Z hreach
    have hcases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 := by omega
    rcases hcases with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_1 R)
        (e97_noBlank_of_nonC (by change (some D : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_2 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_3 R)
        (e97_noBlank_of_nonC (by change (some B : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_4 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_5 R)
        (e97_noBlank_of_nonC (by change (some B : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_6 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_7 R)
        (e97_noBlank_of_nonC (by change (some E : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_8 R)
        (e97_noBlank_of_nonC (by change (some F : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_9 R)
        (e97_noBlank_of_nonC (by change (some D : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_10 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_11 R)
        (e97_noBlank_of_nonC (by change (some E : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_12 R)
        (e97_noBlank_of_nonC (by change (some F : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_13 R)
        (e97_noBlank_of_nonC (by change (some D : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_14 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_15 R)
        (e97_noBlank_of_nonC (by change (some E : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_16 R)
        (e97_noBlank_of_nonC (by change (some F : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_17 R)
        (e97_noBlank_of_nonC (by change (some D : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_18 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_19 R)
        (e97_noBlank_of_nonC (by change (some B : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_20 R)
        (e97_noBlank_of_nonC (by change (some A : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_21 R)
        (e97_noBlank_of_nonC (by change (some E : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_22 R)
        (e97_noBlank_of_nonC (by change (some B : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_23 R)
        (e97_noBlank_of_leftOne (by simp only [Cfg.headRight, ListBlank.append, ListBlank.head_cons])) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_24 R)
        (e97_noBlank_of_nonC (by change (some D : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_25 R)
        (e97_noBlank_of_nonC (by change (some E : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩
    · subst t
      have hnon := e97_transfer_nonblank (e97_at_26 R)
        (e97_noBlank_of_nonC (by change (some B : Option (Fin 6)) ≠ some C; decide)) hreach
      exact hnon ⟨Z, rfl⟩

end CryptidLink.L17

#print axioms CryptidLink.L17.e97_C0_0111_exact27
#print axioms CryptidLink.L17.e97_C0_0111_first_positive_section_return27
