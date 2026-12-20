import Target

private def stepFold (legal : Nat → Prop) [DecidablePred legal] (cand : Nat → Nat × Nat)
    (friendly : Bool) (best : Nat × Nat) (s : Nat) : Nat × Nat :=
  if legal s then
    let c := cand s
    if best.1 < c.1 ∨ (best.1 = c.1 ∧ (if friendly then best.2 < c.2 else c.2 < best.2)) then
      c
    else
      best
  else
    best

private lemma stepFold_fst_ge (legal : Nat → Prop) [DecidablePred legal] (cand : Nat → Nat × Nat)
    (friendly : Bool) (best : Nat × Nat) (s : Nat) :
    best.1 ≤ (stepFold legal cand friendly best s).1 := by
  unfold stepFold
  by_cases h1 : legal s
  · simp only [h1, ↓reduceIte]
    by_cases h2 : best.1 < (cand s).1 ∨
        (best.1 = (cand s).1 ∧ (if friendly then best.2 < (cand s).2 else (cand s).2 < best.2))
    · simp only [h2, ↓reduceIte]
      rcases h2 with hlt | ⟨heq, _⟩
      · exact Nat.le_of_lt hlt
      · exact Nat.le_of_eq heq
    · simp only [h2, ↓reduceIte]
      exact Nat.le_refl _
  · simp only [h1, ↓reduceIte]
    exact Nat.le_refl _

private lemma stepFold_fst_ge_cand (legal : Nat → Prop) [DecidablePred legal] (cand : Nat → Nat × Nat)
    (friendly : Bool) (best : Nat × Nat) (s : Nat) (hs : legal s) :
    (cand s).1 ≤ (stepFold legal cand friendly best s).1 := by
  unfold stepFold
  simp only [hs, ↓reduceIte]
  by_cases h2 : best.1 < (cand s).1 ∨
      (best.1 = (cand s).1 ∧ (if friendly then best.2 < (cand s).2 else (cand s).2 < best.2))
  · simp only [h2, ↓reduceIte]
    exact Nat.le_refl _
  · simp only [h2, ↓reduceIte]
    have hnot : ¬ best.1 < (cand s).1 := fun h => h2 (Or.inl h)
    omega

private lemma foldl_stepFold_fst_ge (legal : Nat → Prop) [DecidablePred legal]
    (cand : Nat → Nat × Nat) (friendly : Bool) :
    ∀ (l : List Nat) (acc : Nat × Nat),
      acc.1 ≤ (l.foldl (stepFold legal cand friendly) acc).1
  | [], _ => Nat.le_refl _
  | s :: l, acc =>
    Nat.le_trans (stepFold_fst_ge legal cand friendly acc s)
      (foldl_stepFold_fst_ge legal cand friendly l _)

private lemma foldl_stepFold_fst_ge_mem (legal : Nat → Prop) [DecidablePred legal]
    (cand : Nat → Nat × Nat) (friendly : Bool) :
    ∀ (l : List Nat) (acc : Nat × Nat) (s : Nat),
      s ∈ l → legal s → (cand s).1 ≤ (l.foldl (stepFold legal cand friendly) acc).1
  | [], _, _, hs, _ => by cases hs
  | a :: l, acc, s, hs, hleg => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact Nat.le_trans (stepFold_fst_ge_cand legal cand friendly acc s hleg)
        (foldl_stepFold_fst_ge legal cand friendly l _)
    · exact foldl_stepFold_fst_ge_mem legal cand friendly l _ s hmem hleg

private lemma foldl_stepFold_eq_acc_or_mem (legal : Nat → Prop) [DecidablePred legal]
    (cand : Nat → Nat × Nat) (friendly : Bool) :
    ∀ (l : List Nat) (acc : Nat × Nat),
      l.foldl (stepFold legal cand friendly) acc = acc ∨
        ∃ s ∈ l, legal s ∧ l.foldl (stepFold legal cand friendly) acc = cand s
  | [], _ => Or.inl rfl
  | a :: l, acc => by
    simp only [List.foldl_cons]
    rcases foldl_stepFold_eq_acc_or_mem legal cand friendly l (stepFold legal cand friendly acc a) with
      h | ⟨s, hs, hleg, heq⟩
    · rw [h]
      unfold stepFold
      by_cases h1 : legal a
      · simp only [h1, ↓reduceIte]
        by_cases h2 : acc.1 < (cand a).1 ∨
            (acc.1 = (cand a).1 ∧ (if friendly then acc.2 < (cand a).2 else (cand a).2 < acc.2))
        · simp only [h2, ↓reduceIte]
          exact Or.inr ⟨a, List.mem_cons_self, h1, rfl⟩
        · simp only [h2, ↓reduceIte]
          exact Or.inl trivial
      · simp only [h1, ↓reduceIte]
        exact Or.inl trivial
    · exact Or.inr ⟨s, List.mem_cons_of_mem a hs, hleg, heq⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro moves hne hpos
  dsimp only
  intro first second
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
  have h_unfold : ∀ (h : Nat) (c : Bool × Bool),
      outcome h c =
        (List.range (h + 1)).foldl
          (stepFold (fun s => 0 < s ∧ s ≤ h ∧ s ∈ moves)
            (fun s => (s + (outcome (h - s) (c.2, c.1)).2, (outcome (h - s) (c.2, c.1)).1))
            c.1)
          (0, 0) := by
    intro h c
    change Nat.strongRecOn (motive := fun _ => (Bool × Bool) → Nat × Nat) h _ c = _
    rw [Nat.strongRecOn, WellFounded.fix_eq]
    congr 1
  set m0 : Nat := sInf moves
  have hm0_mem : m0 ∈ moves := Nat.sInf_mem hne
  have hm0_pos : 0 < m0 := hpos m0 hm0_mem
  have hm0_le : ∀ s ∈ moves, m0 ≤ s := fun s hs => Nat.sInf_le hs
  set B : Nat := m0 - 1
  have hinv : ∀ h : Nat,
      (∀ c : Bool × Bool, (outcome h c).1 + (outcome h c).2 ≤ h) ∧
      (∀ c d : Bool × Bool, h ≤ (outcome h c).1 + (outcome h d).2 + B) := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      by_cases hsmall : h < m0
      · have hzero : ∀ c : Bool × Bool, outcome h c = (0, 0) := by
          intro c
          rw [h_unfold h c]
          rcases foldl_stepFold_eq_acc_or_mem (fun s => 0 < s ∧ s ≤ h ∧ s ∈ moves)
            (fun s => (s + (outcome (h - s) (c.2, c.1)).2, (outcome (h - s) (c.2, c.1)).1))
            c.1 (List.range (h + 1)) (0, 0) with h0 | ⟨s, _, ⟨_, hsh, hsm⟩, _⟩
          · exact h0
          · have := hm0_le s hsm
            omega
        constructor
        · intro c; rw [hzero c]; omega
        · intro c d; rw [hzero c, hzero d]; omega
      · push Not at hsmall
        have hwin : ∀ c : Bool × Bool,
            ∃ s : Nat, 0 < s ∧ s ≤ h ∧ s ∈ moves ∧
              outcome h c = (s + (outcome (h - s) (c.2, c.1)).2, (outcome (h - s) (c.2, c.1)).1) := by
          intro c
          rw [h_unfold h c]
          set legal := fun s => 0 < s ∧ s ≤ h ∧ s ∈ moves
          set cand := fun s => (s + (outcome (h - s) (c.2, c.1)).2, (outcome (h - s) (c.2, c.1)).1)
          have hge_m0 : (cand m0).1 ≤ ((List.range (h + 1)).foldl (stepFold legal cand c.1) (0, 0)).1 :=
            foldl_stepFold_fst_ge_mem legal cand c.1 (List.range (h + 1)) (0, 0) m0
              (List.mem_range.mpr (by omega)) ⟨hm0_pos, hsmall, hm0_mem⟩
          rcases foldl_stepFold_eq_acc_or_mem legal cand c.1 (List.range (h + 1)) (0, 0) with
            h0 | ⟨s, _, hleg, heq⟩
          · rw [h0] at hge_m0
            dsimp [cand] at hge_m0
            omega
          · exact ⟨s, hleg.1, hleg.2.1, hleg.2.2, heq⟩
        have hmax : ∀ (c : Bool × Bool) (s : Nat),
            0 < s → s ≤ h → s ∈ moves →
              s + (outcome (h - s) (c.2, c.1)).2 ≤ (outcome h c).1 := by
          intro c s hs1 hs2 hs3
          rw [h_unfold h c]
          exact foldl_stepFold_fst_ge_mem (fun s => 0 < s ∧ s ≤ h ∧ s ∈ moves)
            (fun s => (s + (outcome (h - s) (c.2, c.1)).2, (outcome (h - s) (c.2, c.1)).1))
            c.1 (List.range (h + 1)) (0, 0) s (List.mem_range.mpr (by omega)) ⟨hs1, hs2, hs3⟩
        constructor
        · intro c
          rcases hwin c with ⟨s, hs1, hs2, _, heq⟩
          rw [heq]
          have hih := (ih (h - s) (by omega)).1 (c.2, c.1)
          omega
        · intro c d
          rcases hwin d with ⟨s, hs1, hs2, hs3, heq⟩
          have h1 : s + (outcome (h - s) (c.2, c.1)).2 ≤ (outcome h c).1 :=
            hmax c s hs1 hs2 hs3
          have h2 : (outcome h d).2 = (outcome (h - s) (d.2, d.1)).1 := by
            rw [heq]
          have hih := (ih (h - s) (by omega)).2 (d.2, d.1) (c.2, c.1)
          omega
  refine ⟨B, fun heap => ?_⟩
  have h1 := (hinv heap).1 first
  have h2 := (hinv heap).1 second
  have h3 := (hinv heap).2 first second
  have h4 := (hinv heap).2 second first
  change (Int.ofNat (outcome heap second).1 - Int.ofNat (outcome heap first).1).natAbs ≤ B ∧
    (Int.ofNat (outcome heap second).2 - Int.ofNat (outcome heap first).2).natAbs ≤ B
  simp only [Int.ofNat_eq_natCast]
  constructor <;> omega
