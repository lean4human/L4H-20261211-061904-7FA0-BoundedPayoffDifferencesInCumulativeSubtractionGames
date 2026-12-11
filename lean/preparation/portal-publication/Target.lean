import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ moves : Set Nat, moves.Nonempty → (∀ s ∈ moves, 0 < s) →
      let outcome : Nat → (Bool × Bool) → Nat × Nat :=
        fun heap =>
          Nat.strongRecOn (motive := fun _ => (Bool × Bool) → Nat × Nat) heap
            (fun h previous convention =>
              (List.range (h + 1)).foldl
                (fun best s =>
                  if legal : 0 < s ∧ s ≤ h ∧ s ∈ moves then
                    let reply := previous (h - s)
                      (Nat.sub_lt (lt_of_lt_of_le legal.1 legal.2.1) legal.1)
                      (convention.2, convention.1)
                    let candidate := (s + reply.2, reply.1)
                    if best.1 < candidate.1 ∨
                        (best.1 = candidate.1 ∧
                          (if convention.1 then best.2 < candidate.2
                           else candidate.2 < best.2)) then
                      candidate
                    else
                      best
                  else
                    best)
                (0, 0))
      ∀ first second : Bool × Bool, ∃ bound : Nat, ∀ heap : Nat,
        let before := outcome heap first
        let after := outcome heap second
        (Int.ofNat after.1 - Int.ofNat before.1).natAbs ≤ bound ∧
          (Int.ofNat after.2 - Int.ofNat before.2).natAbs ≤ bound
