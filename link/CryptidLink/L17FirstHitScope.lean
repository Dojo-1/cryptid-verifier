import CryptidLink.L17G1E60FirstReturn
import CryptidLink.L17G3E60FirstReturn

/-!
E95 — first arrival, NOT return to the same checkpoint section.

The source of the E88/E94 first-hit statements is C-mode with
a structurally nonblank left tape. The target is blank-left C.
They are therefore first arrivals into the E76BlankLeftC section,
not repeated visits to that section. The endpoint cannot be
definitionally plugged back into `widthFourCutSource`.
Later machine transitions may re-enter a guarded E60 source; no
such closure or blank-orbit reachability is inferred here.

Historical theorem names with "first_blankLeftC" remain unchanged.
This module introduces an explicit type and negative boundary lemmas
without weakening, renaming or altering their original statements.
-/

open BusyBeaver BusyBeaver.SixState Turing
namespace CryptidLink.L17

private abbrev E95Bits := ListBlank (Fin 2)
local notation "push" => @ListBlank.append (Fin 2) _
private abbrev E95Q := ([1, 0] : List (Fin 2))

/-- First raw-machine arrival at a blank-left C configuration.
Unlike a first *return*, the source is NOT assumed in that section. -/
def E95FirstHitBlankLeftC
    (source : Cfg (Fin 2) (Fin 6)) (clock : ℕ) : Prop :=
  (∃ Z : E95Bits,
    ReachesIn target clock source (Cfg.headRight C default Z)) ∧
  (∀ t : ℕ, t < clock →
    ∀ Z : E95Bits,
      ¬ ReachesIn target t source (Cfg.headRight C default Z))

/-- Regardless of the right word, E60's width-four source has a
nonzero nearest-left bit. This is a fixed physical tape guard,
not a semantic property of every C configuration. -/
theorem e95_widthFour_source_left_head_one
    (u v : ℕ) (S : E95Bits) :
    (widthFourCutSource u v S).tape.left.head = (1 : Fin 2) := by
  change (push (([1, 0] : List (Fin 2)) ^ 2) _).head = (1 : Fin 2)
  rw [ListBlank.append_pow_succ ([1, 0] : List (Fin 2)) 1]
  simp only [ListBlank.append, ListBlank.head_cons]

/-- Thus the source of either E88 or E94 is NOT in the target
blank-left C section, even though its control state is C. -/
theorem e95_widthFour_source_not_blankLeftC
    (u v : ℕ) (S : E95Bits) :
    ¬ E76BlankLeftC (widthFourCutSource u v S) := by
  rintro ⟨Z, hz⟩
  have heq := congrArg
    (fun c : Cfg (Fin 2) (Fin 6) => c.tape.left.head) hz
  have hone := e95_widthFour_source_left_head_one u v S
  have hzero :
      (Cfg.headRight C (default : E95Bits) Z).tape.left.head =
      (0 : Fin 2) := by rfl
  exact (by decide : (1 : Fin 2) ≠ 0)
    (hone.symm.trans (heq.trans hzero))

/-- The immediate target of a first-hit cannot already equal an E60
width-four source. This DOES NOT forbid reaching one again after
additional raw machine transitions. -/
theorem e95_no_zero_step_reentry_to_widthFour
    (u v : ℕ) (S Z : E95Bits) :
    Cfg.headRight C default Z ≠ widthFourCutSource u v S := by
  intro h
  exact e95_widthFour_source_not_blankLeftC u v S ⟨Z, h.symm⟩

/-- E88 is a first HIT from a nonblank-left source, with the
original all-parameters / arbitrary right exterior guarantee. -/
theorem e95_G1_first_hit
    (m u v : ℕ) (R : E95Bits) :
    E95FirstHitBlankLeftC
      (widthFourCutSource u v
        (push [1] (push (E95Q ^ 7) (push [1, 1, 0, 1]
          (push (E95Q ^ (m + 1)) (push [1, 1, 1] R))))))
      (214 + 6 * (m + 1) + 2 * u + 4 * v) :=
  e88_G1_E60_first_blankLeftC m u v R

/-- E94 is a first HIT from a nonblank-left source. -/
theorem e95_G3_first_hit
    (m u v : ℕ) (R : E95Bits) :
    E95FirstHitBlankLeftC
      (widthFourCutSource u v
        (push [1, 1, 1] (push (E95Q ^ 7) (push [1, 1, 0, 1]
          (push (E95Q ^ (m + 1)) (push [1, 1, 1] R))))))
      (268 + 6 * (m + 1) + 2 * u + 2 * v) :=
  e94_G3_E60_first_blankLeftC m u v R

end CryptidLink.L17

#print axioms CryptidLink.L17.e95_widthFour_source_left_head_one
#print axioms CryptidLink.L17.e95_widthFour_source_not_blankLeftC
#print axioms CryptidLink.L17.e95_no_zero_step_reentry_to_widthFour
#print axioms CryptidLink.L17.e95_G1_first_hit
#print axioms CryptidLink.L17.e95_G3_first_hit
