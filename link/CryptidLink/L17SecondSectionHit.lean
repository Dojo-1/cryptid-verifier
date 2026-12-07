import CryptidLink.L17FirstHitScope
import CryptidLink.L17WindowFinal

/-!
E96 — two genuine section hits, NOT an infinite two-step loop.

Every blank-left C state reading 1 makes a 2-step C -> B -> C
excursion to blank-left C, shifting the head two cells left and
prefixing the right tape with 011. This is the first positive-time
return to the blank-left-C section. The new head reads 0, so that
same C1 rule cannot be immediately iterated.

E71's fully specified G1/G3 E60 first-arrival terminal words both
start with 1. E95/E88/E94 + the exact local 2-step machine path
therefore certify two consecutive blank-left-C visits:
at T and T+2, and no other such visit before T+2.
No claim of a third visit, global closure or nonhalting follows.
-/

open BusyBeaver BusyBeaver.SixState Turing
namespace CryptidLink.L17

private abbrev E96Bits := ListBlank (Fin 2)
local notation "push" => @ListBlank.append (Fin 2) _
private abbrev E96P := ([0, 1] : List (Fin 2))
private abbrev E96Q := ([1, 0] : List (Fin 2))
private abbrev E96I := ([1] : List (Fin 2))

/-- After one step from blank-left C reading 1, control is B and
the head is one cell to the left, currently reading 0. -/
theorem e96_C1_first_step_B (R : E96Bits) :
    ReachesIn target 1
      (Cfg.headRight C default (push [1] R))
      (Cfg.headRight B default (push [0, 1] R)) := by
  l17_exact_steps

/-- Two exact raw transitions reach the blank-left C section
again, with the three-bit prefix 011. -/
theorem e96_C1_two_step_section_return (R : E96Bits) :
    ReachesIn target 2
      (Cfg.headRight C default (push [1] R))
      (Cfg.headRight C default (push [0, 1, 1] R)) := by
  l17_exact_steps

/-- This is the first POSITIVE section return: the only strictly
intermediate configuration is B, not C. -/
theorem e96_C1_first_positive_section_return (R : E96Bits) :
    ReachesIn target 2
      (Cfg.headRight C default (push [1] R))
      (Cfg.headRight C default (push [0, 1, 1] R)) ∧
    (∀ t : ℕ, 0 < t → t < 2 →
      ∀ Z : E96Bits,
        ¬ ReachesIn target t
          (Cfg.headRight C default (push [1] R))
          (Cfg.headRight C default Z)) := by
  constructor
  · exact e96_C1_two_step_section_return R
  · intro t hpos ht Z hreach
    have hone : t = 1 := by omega
    subst t
    have heq : Cfg.headRight C default Z =
        Cfg.headRight B default (push [0, 1] R) :=
      Option.some.inj (hreach.symm.trans (e96_C1_first_step_B R))
    have hq := congrArg
      (fun c : Cfg (Fin 2) (Fin 6) => c.q) heq
    change (some C : Option (Fin 6)) = some B at hq
    exact (by decide : (some C : Option (Fin 6)) ≠ some B) hq

/-- The immediate two-step section endpoint reads 0, not 1.
Therefore the same 2-step C1 theorem cannot simply be iterated
from this endpoint. It may of course continue by other transitions. -/
theorem e96_second_section_hit_reads_zero (R : E96Bits) :
    (Cfg.headRight C default (push [0, 1, 1] R)).tape.right.head =
      (0 : Fin 2) := by
  change (push [0, 1, 1] R).head = (0 : Fin 2)
  simp only [ListBlank.append, ListBlank.head_cons]

/-- A generic exact first-arrival followed by a terminal right bit 1
has its SECOND section hit at T+2 and no other section visit at any
raw clock less than T+2. -/
theorem e96_first_hit_followed_by_two_step_return
    {source : Cfg (Fin 2) (Fin 6)} {clock : ℕ} (R : E96Bits)
    (hFirst : E95FirstHitBlankLeftC source clock)
    (hEnd : ReachesIn target clock source
      (Cfg.headRight C default (push [1] R))) :
    ReachesIn target (clock + 2) source
      (Cfg.headRight C default (push [0, 1, 1] R)) ∧
    (∀ t : ℕ, t < clock + 2 →
      ∀ Z : E96Bits,
        ReachesIn target t source (Cfg.headRight C default Z) →
        t = clock) := by
  constructor
  · exact hEnd.trans (e96_C1_two_step_section_return R)
  · intro t ht Z hreach
    by_cases hlt : t < clock
    · exact False.elim ((hFirst.2 t hlt Z) hreach)
    · by_cases heq : t = clock
      · exact heq
      · have ht1 : t = clock + 1 := by omega
        subst t
        have hmid := hEnd.trans (e96_C1_first_step_B R)
        have hcfg : Cfg.headRight C default Z =
            Cfg.headRight B default (push [0, 1] R) :=
          Option.some.inj (hreach.symm.trans hmid)
        have hq := congrArg
          (fun c : Cfg (Fin 2) (Fin 6) => c.q) hcfg
        change (some C : Option (Fin 6)) = some B at hq
        exact False.elim
          ((by decide : (some C : Option (Fin 6)) ≠ some B) hq)

private abbrev e96_G1_source (m u v : ℕ) (R : E96Bits) :=
  widthFourCutSource u v
    (push [1] (push (E96Q ^ 7) (push [1, 1, 0, 1]
      (push (E96Q ^ (m + 1)) (push [1, 1, 1] R)))))

private abbrev e96_G3_source (m u v : ℕ) (R : E96Bits) :=
  widthFourCutSource u v
    (push [1, 1, 1] (push (E96Q ^ 7) (push [1, 1, 0, 1]
      (push (E96Q ^ (m + 1)) (push [1, 1, 1] R)))))

private abbrev e96_G1_tail (m u v : ℕ) (R : E96Bits) :=
  push (E96I ^ (2 * u + 5))
    (push (E96P ^ (v + 8))
      (push [0, 1, 0, 1, 0, 0]
        (push (E96Q ^ (16 + (m + 1))) R)))

private abbrev e96_G3_tail (m u v : ℕ) (R : E96Bits) :=
  push (E96I ^ (2 * u))
    (push (E96Q ^ 7)
      (push (E96I ^ (2 * v + 4))
        (push (E96P ^ (21 + (m + 1))) (push [0] R))))

/-- All G1 E71 terminal words have an initial 1. -/
private theorem e96_G1_terminal_prefix_one (m u v : ℕ) (R : E96Bits) :
    push (E96I ^ (2 * u + 6))
      (push (E96P ^ (v + 8))
        (push [0, 1, 0, 1, 0, 0]
          (push (E96Q ^ (16 + (m + 1))) R))) =
    push [1] (e96_G1_tail m u v R) := by
  change push (E96I ^ (2 * u + 6)) _ =
    push [1] (push (E96I ^ (2 * u + 5)) _)
  rw [show 2 * u + 6 = 1 + (2 * u + 5) by omega,
    ListBlank.append_pow_add]
  rfl

/-- All G3 E71 terminal words have an initial 1, including u=0. -/
private theorem e96_G3_terminal_prefix_one (m u v : ℕ) (R : E96Bits) :
    push (E96I ^ (2 * u + 1))
      (push (E96Q ^ 7)
        (push (E96I ^ (2 * v + 4))
          (push (E96P ^ (21 + (m + 1))) (push [0] R)))) =
    push [1] (e96_G3_tail m u v R) := by
  change push (E96I ^ (2 * u + 1)) _ =
    push [1] (push (E96I ^ (2 * u)) _)
  rw [show 2 * u + 1 = 1 + 2 * u by omega,
    ListBlank.append_pow_add]
  rfl

/-- From each G1 E60 source, blank-left C occurs at T and T+2.
There is no other blank-left C state at raw time 0 <= t < T+2.
This remains a finite-horizon first-two-hit result, not a closed loop. -/
theorem e96_G1_first_two_section_hits
    (m u v : ℕ) (R : E96Bits) :
    ReachesIn target
      ((214 + 6 * (m + 1) + 2 * u + 4 * v) + 2)
      (e96_G1_source m u v R)
      (Cfg.headRight C default (push [0, 1, 1] (e96_G1_tail m u v R))) ∧
    (∀ t : ℕ,
      t < (214 + 6 * (m + 1) + 2 * u + 4 * v) + 2 →
      ∀ Z : E96Bits,
        ReachesIn target t (e96_G1_source m u v R)
          (Cfg.headRight C default Z) →
        t = 214 + 6 * (m + 1) + 2 * u + 4 * v) := by
  have hEnd := e71_one_full_E60_exact m u v R
  rw [e96_G1_terminal_prefix_one m u v R] at hEnd
  exact e96_first_hit_followed_by_two_step_return
    (e96_G1_tail m u v R)
    (e95_G1_first_hit m u v R) hEnd

/-- Corresponding G3 finite-horizon first two section visits, with
exact full configuration and the arbitrary symbolic right exterior. -/
theorem e96_G3_first_two_section_hits
    (m u v : ℕ) (R : E96Bits) :
    ReachesIn target
      ((268 + 6 * (m + 1) + 2 * u + 2 * v) + 2)
      (e96_G3_source m u v R)
      (Cfg.headRight C default (push [0, 1, 1] (e96_G3_tail m u v R))) ∧
    (∀ t : ℕ,
      t < (268 + 6 * (m + 1) + 2 * u + 2 * v) + 2 →
      ∀ Z : E96Bits,
        ReachesIn target t (e96_G3_source m u v R)
          (Cfg.headRight C default Z) →
        t = 268 + 6 * (m + 1) + 2 * u + 2 * v) := by
  have hEnd := e71_three_full_E60_exact m u v R
  rw [e96_G3_terminal_prefix_one m u v R] at hEnd
  exact e96_first_hit_followed_by_two_step_return
    (e96_G3_tail m u v R)
    (e95_G3_first_hit m u v R) hEnd

end CryptidLink.L17

#print axioms CryptidLink.L17.e96_C1_first_step_B
#print axioms CryptidLink.L17.e96_C1_two_step_section_return
#print axioms CryptidLink.L17.e96_C1_first_positive_section_return
#print axioms CryptidLink.L17.e96_second_section_hit_reads_zero
#print axioms CryptidLink.L17.e96_first_hit_followed_by_two_step_return
#print axioms CryptidLink.L17.e96_G1_first_two_section_hits
#print axioms CryptidLink.L17.e96_G3_first_two_section_hits
