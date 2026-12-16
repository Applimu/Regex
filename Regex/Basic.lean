/-
  This file contains the definition of the Brzozowski derivative,
  proofs verifying some properties of the derivative.

  The most important definition in this file is `Regex.derivative`
-/

import Regex.Defs
import Regex.Matches
import Regex.Simp

namespace Regex

instance : Append Regex where
  append r₁ r₂:= simp (concat r₁ r₂)

instance : OrOp Regex where
  or r₁ r₂ := simp (union r₁ r₂)

/--
  Takes the Brzozowski derivative of the regex on the left by accepting a new character `c`

  This process can be concieved as finding the largest language `rᴰ` such that `crᴰ ⊆ r`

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
  Proof that the derivative is the supremum of all regular languages such that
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
  string rather than a single character, by repeated differentiation
  for each character
-/
def string_derivative (s: String) (r: Regex): Regex :=
  s.toList.foldl (fun r c => r.derivative c) r |> simp

/--
  Returns true iff the string matches the regex. This is the `Decidable` instance
  for the `Matches` statement.
-/
def match_full (s: String) (r: Regex) : Bool := null ⊆ (r.string_derivative s)

instance (r: Regex) (s: String): Decidable (r.Matches s) := decidable_of_iff (null ⊆ string_derivative s r) (by
  unfold string_derivative
  simp
  have := String.eq_join_toList s
  generalize s.toList = l at *
  subst this
  induction l generalizing r
  case nil =>
    simp
  case cons c l' ih =>
    simp at *
    rw [← derivative_matches_iff]
    exact ih (derivative c r)
)

end Regex
