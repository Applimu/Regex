/-
  This file contains the definition of the Brzozowski derivative
  proofs verifying some properties of the derivative.

  The most important definition in this file is `Regex.derivative`
-/

import Regex.Defs
import Regex.Matches


namespace Regex


/--
  Returns whether r₁ is a sublanguage of r₂. If it returns none then it is
  not obvious whether it is a sublanguage or not.

  Although theoretically this could be a complete decision procedure, it is not
  currently one right now, as from what I can tell the standard proof that
  it is decidable whether one language is a subset of another is done by just converting to
  DFAs.
-/
def isSublang: (r₁ r₂: Regex) → Option Bool
  | empty, _ => true
  | r, empty => decide $ r ⊆ empty
  | null, r => decide $ r ⊆ null
  | r, null => decide $ r ⊆ null
  | char c, r => decide $ char c ⊆ r

  | concat r₁ r₂, star r₃ =>
    if r₁ ⊆ null then r₂.isSublang (star r₃) else
    if r₂ ⊆ null then r₁.isSublang (star r₃) else none
  | concat r₁ r₂, char c =>
    if r₁ ⊆ null then r₂.isSublang (char c) else
    if r₂ ⊆ null then r₁.isSublang (char c) else false
  | concat r₁ r₂, concat r₃ r₄ =>
    if r₁ ⊆ null then r₂.isSublang (concat r₃ r₄) else
    if r₂ ⊆ null then r₁.isSublang (concat r₃ r₄) else
    if r₃ ⊆ null then (concat r₁ r₂).isSublang r₄ else
    if r₄ ⊆ null then (concat r₁ r₂).isSublang r₃ else
    -- none of them are subnull

    let l := r₁.isSublang r₃
    let r := r₂.isSublang r₄
    if l = true ∧ r = true
    then true
    else none -- this part is non-trivial

  | union r₁ r₂, r₃ => do
    let l ← r₁.isSublang r₃
    let r ← r₂.isSublang r₃
    l && r
  | r₁, union r₂ r₃ =>
    if r₁.isSublang r₂ = some true then true else
    if r₁.isSublang r₃ = some true then true else
    none -- this part is also nontrivial i think
  | star r₁, concat r₂ r₃ => do
    let left ← (star r₁).isSublang r₂
    let right ← (star r₁).isSublang r₃
    left && right
  | star r₁, star r₂ => r₁.isSublang (star r₂)
  | star _, char _ => false

-- theorem isSublang_eq_true_imp {r₁ r₂: Regex} : r₁.isSublang r₂ = some true → r₁ ⊆ r₂ := by sorry

/--
  Simplifies a regular expression to a simpler equivalent expression.

  Simply applies certain rules as they work.
-/
def simp : Regex → Regex
  | empty => empty
  | char c => char c
  | null => null
  | star r => match r.simp with
    | null => null  -- ε* = ε
    | empty => null -- ∅* = ε

    | star r₂ => star r₂ -- r** = r*
    | r => star r
  | union r₁ r₂ =>
    match r₁.simp, r₂.simp with
      | r, empty
      | empty, r => r
      | star r', null
      | null, star r' => star r'
      | union r₁ r₂, r₃ => union r₁ (union r₂ r₃)
      | r₁, r₂ => match r₁.isSublang r₂ with
        | true => r₂
        | _ => match r₂.isSublang r₁ with
          | true => r₁
          | _ => union r₁ r₂

  | concat r₁ r₂ =>
    match r₁.simp, r₂.simp with
      | empty, _
      | _, empty => empty
      | null, r
      | r, null => r
      | star r₁, star r₂ => if r₁ = r₂ then star r₁ else concat (star r₁) (star r₂)
      | concat r₁ r₂, r₃ => concat r₁ (concat r₂ r₃)
      | r₁, r₂ => concat r₁ r₂

/-
  I'll probably have to refactor the simplification function to make this
  provable at all.
-/
theorem simp_eq_empty_iff : simp r = empty ↔ r ⊆ empty := by sorry

theorem simp_sub_self : simp r ⊆ r := by sorry


instance : Append Regex where
  append r₁ r₂:= simp (concat r₁ r₂)

instance : OrOp Regex where
  or r₁ r₂ := simp (union r₁ r₂)

/--
  Takes the Brzozowski derivative of the regex on the left by accepting a new character

  This could be thought of as finding the largest language `rᴰ` such that `crᴰ ⊆ r`

  i.e. for all `e` such that `ce ⊆ r` we have that `e ⊆ rᴰ` so in a categorical sense it's kind of like
  an expoential object `[c, r]` of regular languages.
-/
def derivative (c: Char) : Regex → Regex
  | .char c' =>
    if c' = c
    then null
    else empty
  | .star r => concat (r.derivative c) (star r)
  | .union r₁ r₂ => union (r₁.derivative c) (r₂.derivative c)
  | .concat r₁ r₂ =>
    if null ⊆ r₁
    then union (concat (r₁.derivative c) r₂) (r₂.derivative c)
    else concat (r₁.derivative c) r₂
  | .null => empty
  | .empty => empty

/--
  Proof that `cr ⊆ rᴰ`
-/
theorem char_concat_derivative_sub_self (c: Char) (r: Regex): (char c).concat (r.derivative c) ⊆ r := by
  induction r <;> (intro s hs) <;> cases hs <;> try simp_all
  next r c' s₁ hc' hs =>
    dsimp [derivative] at hs
    split at hs
    case isTrue heq =>
      subst heq
      obtain rfl := null_matches_imp_eq_empty hs
      simp
    case isFalse hneq =>
      nomatch hs
  next r ih s₁ s₂ hs₁ hs₂ =>
    obtain rfl := hs₁
    unfold derivative at hs₂
    cases hs₂
    case concat s₁ s₂ hs₁ hs₂ =>
    rw [← String.append_assoc]
    apply Matches.star_cons _ _ r hs₂
    apply ih
    refine Matches.concat (char c) (derivative c r) ?_ hs₁
    exact Matches.char c
  next r₁ r₂ r₁_sub r₂_sub s₁ s₂ hs₁ hs₂ =>
    subst hs₁
    cases hs₂
    case left hs₂ =>
      left
      apply r₁_sub
      exact Matches.concat (char c) (derivative c r₁) (Matches.char c) hs₂
    case right hs₂ =>
      right
      apply r₂_sub
      exact Matches.concat (char c) (derivative c r₂) (Matches.char c) hs₂
  next r₁ r₂ r₁_sub r₂_sub s₁ s₂ hs₁ hs₂ =>
    cases hs₁
    unfold derivative at hs₂
    split at hs₂
    case isTrue r₁_nullable =>

      cases hs₂
      case left hs₂ =>
        cases hs₂
        case concat s₁ s₂ hs₁ hs₂ =>
          exists String.singleton c ++ s₁, s₂
          constructor
          · exact String.append_assoc
          · constructor
            · apply r₁_sub
              refine Matches.concat _ _ ?_ hs₁
              exact Matches.char c
            · exact hs₂
      case right hs₂ =>
        exists "", String.singleton c ++ s₂
        constructor
        · simp only [String.empty_append]
        constructor
        · exact r₁_nullable (Matches.null)
        · apply r₂_sub
          refine Matches.concat _ _ ?_ hs₂
          exact Matches.char c
    case isFalse r₁_not_nullable =>
      simp [Subset, sublang] at r₁_not_nullable
      cases hs₂
      case concat s₁ s₂ hs₁ hs₂ =>
        exists String.singleton c ++ s₁, s₂
        constructor
        · exact String.append_assoc
        constructor
        · apply r₁_sub
          refine Matches.concat _ _ ?_ hs₁
          exact Matches.char c
        · exact hs₂
  next s₁ s₂ hs₁ hs₂ =>
    unfold derivative at hs₂
    nomatch hs₂
  next s₁ s₂ hs₁ hs₂ =>
    unfold derivative at hs₂
    nomatch hs₂

-- TODO: Move this to `Matches.lean`
theorem star_union_star_sub_union_star {r₁ r₂: Regex} : (r₁.star.union r₂.star) ⊆ (r₁.union r₂).star := by
  intro s hs
  simp [Regex.star_matches_iff] at *
  rcases hs with h | h
  <;> obtain ⟨l, hl, rfl⟩ := h
  <;> refine ⟨l, ?_, rfl⟩
  <;> intro s hs
  · left
    exact hl s hs
  · right
    exact hl s hs


/--
  Proof that if `"c" ++ s` matches `r` then `s` matches `rᴰ`
-/
theorem derivative_matches_of_append_matches {r: Regex} : r.Matches (String.singleton c ++ s) → (r.derivative c).Matches s := by
  induction r generalizing s <;> simp_all [star_matches_iff',  derivative]
  case star r' ih =>
    intro l hl heq
    replace heq := String.join_eq_singleton_append_imp (by
      intro i hi rfl
      exact (hl "" hi).right rfl
    ) heq
    obtain ⟨s₀, l', rfl, rfl⟩ := heq
    simp at hl
    exists s₀, String.join l', rfl, ?_, l', ?_
    · apply ih
      exact hl.left
    · intro sᵢ hsᵢ
      exact hl.right sᵢ hsᵢ
    · rfl
  case union r₁ r₂ ih₁ ih₂ =>
    rintro (h | h)
    · left
      apply ih₁ h
    · right
      apply ih₂ h
  case concat r₁ r₂ ih₁ ih₂ =>
    intro s₁ s₂ heq hs₁ hs₂
    simp [String.append_eq_append_iff] at heq
    rcases heq with ⟨as, (⟨rfl , rfl⟩ | ⟨rfl , rfl⟩), rfl⟩ | ⟨bs, rfl, rfl⟩
    · have null_sub: null ⊆ r₁ := by simp [hs₁]
      rw [if_pos null_sub]
      simp
      right
      apply ih₂ hs₂
    · simp at hs₂
      split <;> simp_all
      case isTrue h_null =>
        left
        exists "", s, rfl
        constructor
        · apply ih₁
          simp [hs₁]
        · exact hs₂
      case isFalse h_null =>
        exists "", s, rfl
        constructor
        · apply ih₁
          simp [hs₁]
        · exact hs₂
    · split <;> simp
      case isTrue h_null =>
        left
        exists bs, s₂, rfl
        constructor
        · apply ih₁
          exact hs₁
        · exact hs₂
      case isFalse h_null =>
        exists bs, s₂, rfl
        constructor
        · apply ih₁
          exact hs₁
        · exact hs₂


/--
  Proof that the derivative is the supremum of all languages such that
  `ce ⊆ r`
-/
theorem derivative_supremum (c: Char) (r e: Regex) : (char c).concat e ⊆ r → e ⊆ r.derivative c := by
  intro h_sub s hs
  apply derivative_matches_of_append_matches
  exact h_sub (Matches.concat (char c) e (Matches.char c) hs)


theorem derivative_matches_imp_append_matches {r: Regex} : (r.derivative c).Matches s → r.Matches (String.singleton c ++ s) := by
  intro h
  induction r generalizing s <;> simp_all [derivative, star_matches_iff]
  case char c' =>
    split at h
    case isTrue heq =>
      subst heq
      simp_all
    case isFalse hneq =>
      nomatch h
  case union r₁ r₂ ih₁ ih₂ =>
    rcases h with (hs₁ | hs₂)
    · left
      apply ih₁ hs₁
    · right
      apply ih₂ hs₂
  case concat r₁ r₂ ih₁ ih₂ =>
    split at h <;> simp at h
    case isTrue null_sub =>
      rcases h with ⟨s₁, s₂, rfl, hs₁, hs₂⟩ | hs
      exists (String.singleton c ++ s₁), s₂, ?_, ?_
      · exact String.append_assoc
      · apply ih₁ hs₁
      · exact hs₂
      exists "", (String.singleton c ++ s), rfl, ?_
      · simp at null_sub
        exact null_sub
      · apply ih₂ hs
    case isFalse null_sub =>
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := h
      exists (String.singleton c ++ s₁), s₂, ?_, ?_
      · exact String.append_assoc
      · apply ih₁ hs₁
      · exact hs₂
  case star r' ih =>
    obtain ⟨s₁, s₂, rfl, hs₁, l, hl, rfl⟩ := h
    exists (String.singleton c ++ s₁) :: l
    constructor
    · simp
      constructor
      · apply ih hs₁
      · exact hl
    · simp [String.append_assoc]

theorem derivative_matches_iff {r: Regex}: (r.derivative c).Matches s ↔ r.Matches (String.singleton c ++ s) where
  mp := derivative_matches_imp_append_matches
  mpr := derivative_matches_of_append_matches


theorem derivative_monotonic (c: Char) (r₁ r₂: Regex): r₁ ⊆ r₂ → derivative c r₁ ⊆ derivative c r₂ := by
  intro hr s hs
  apply derivative_matches_of_append_matches
  apply hr
  apply derivative_matches_imp_append_matches
  exact hs





/--
  takes the Brzozowski derivative on the right
-/
def rderivative  (c: Char) : Regex → Regex
  | .char c' =>
    if c' = c
    then null
    else empty
  | .star r =>
    concat (star r) (r.rderivative c)
  | .union r₁ r₂ =>
    union (r₁.rderivative c) (r₂.rderivative c)
  | .concat r₁ r₂ =>
    if null ⊆ r₂
    then union (concat r₁ (r₂.rderivative c)) (concat r₁ (r₂.derivative c))
    else concat r₁ (r₂.rderivative c)
  | .null => empty
  | .empty => empty

/--
  Takes the Brzozowski derivative of the regex for a whole
  string rather than a single character.

  Though the algorithm currently implemented for doing this is simply just repeating the
  derivative for a single character on each character of the provided string.
-/
def matchs (s: String) (r: Regex): Regex :=
  s.toList.foldl (fun r c => r.derivative c) r |> simp

/--
  Returns true iff the string matches the regex
-/
def match_full (s: String) (r: Regex) : Bool := null ⊆ (r.matchs s)

end Regex

/--
  I probably need to create a model of DFAs to actually prove this.
-/
theorem pumping_lemma (r: Regex) : ∃p, ∀s: String, p < s.length →
  ∃x y z: String,
    s = x ++ y ++ z ∧
    y ≠ "" ∧
    (x ++ y).length ≤ p ∧
    (Regex.string x).concat ((Regex.string y).star.concat (Regex.string z)) ⊆ r
  := by sorry
