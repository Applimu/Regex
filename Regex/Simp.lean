/-
This file contains the code for the simplifier, which converts a given
regular expression into a new expression according to some rules.
-/
import Regex.Defs
import Regex.Matches


namespace Regex

/--
  A partial decision procedure for deciding whether one language is a sublanguage
  of another.

  Although this theoretically could be a complete decision procedure, from what I can tell
  the standard proof that this problem is decidable is done by just converting to
  DFAs which we have not done here.
-/
def isSublang_attach : (r₁ r₂: Regex) → Option (Decidable (r₁ ⊆ r₂))
  | empty, r => some (isTrue (sub_empty r))
  | r, empty => some inferInstance
  | null, r => some inferInstance
  | r, null => some inferInstance
  | char c, r => some inferInstance

  | concat r₁ r₂, star r₃ =>
    match r₁.isSublang_attach (star r₃), r₂.isSublang_attach (star r₃) with
    | some (isTrue h₁), some (isTrue h₂) => some <| isTrue (by
      apply trans ((star r₃).concat (star r₃))
      · exact concat_sub h₁ h₂
      · exact star_concat_star_sub_self
    )
    | _, _ => none
  | concat r₁ r₂, char c => do
    if h₁: r₁ ⊆ null then
      let t ← r₂.isSublang_attach (char c)
      return decidable_of_iff (r₂ ⊆ char c ∨ r₁ ⊆ empty) (concat_sub_char_iff_sub_null h₁)
    else if h₂: r₂ ⊆ null then
      let t ← r₁.isSublang_attach (char c)
      return decidable_of_iff (r₁ ⊆ char c ∨ r₂ ⊆ empty) (concat_sub_char_iff_sub_null' h₂)
    else
      return decidable_of_iff (r₁ ⊆ empty ∨ r₂ ⊆ empty) (by simp_all)
  | concat r₁ r₂, concat r₃ r₄ => do
    if h₁: r₁ ⊆ null then
      let t ← r₂.isSublang_attach (concat r₃ r₄)
      return decidable_of_iff' (r₂ ⊆ concat r₃ r₄ ∨ r₁ ⊆ empty) (by
        constructor
        · intro h
          obtain h' | h' := sub_null_imp_empty_or_null r₁ h₁
          · exact Or.inr h'
          · left
            apply trans (null.concat r₂)
            · exact null_concat_left r₂
            apply trans (r₁.concat r₂)
            · exact concat_sub h' fun ⦃s⦄ a => a
            · exact trans (r₃.concat r₄) h fun ⦃s⦄ a => a
        · rintro (h | h)
          · apply trans (null.concat r₂)
            · exact concat_sub h₁ fun ⦃s⦄ a => a
            exact null_concat_sub_iff.mpr h
          · apply trans empty
            · refine concat_sub_empty_iff.mpr ?_
              exact Or.inl h
            · exact sub_empty (r₃.concat r₄)
      )
    else
    if h₂: r₂ ⊆ null then
      let t ← r₁.isSublang_attach (concat r₃ r₄)
      return decidable_of_iff' (r₁ ⊆ concat r₃ r₄ ∨ r₂ ⊆ empty) (by
        constructor
        · intro h
          obtain h' | h' := sub_null_imp_empty_or_null r₂ h₂
          · exact Or.inr h'
          · left
            apply trans (r₁.concat null)
            · exact sub_concat_null_iff.mpr fun ⦃s⦄ a => a -- null_concat_right r₂
            apply trans (r₁.concat r₂)
            · exact concat_sub (fun ⦃s⦄ a => a) h'
            · exact trans (r₃.concat r₄) h fun ⦃s⦄ a => a
        · rintro (h | h)
          · apply trans (r₁.concat null)
            · exact concat_sub (fun ⦃s⦄ a => a) h₂
            exact concat_null_sub_iff.mpr h
          · apply trans empty
            · refine concat_sub_empty_iff.mpr ?_
              exact Or.inr h
            · exact sub_empty (r₃.concat r₄)
      )
    else

    let l ← r₁.isSublang_attach r₃
    let r ← r₂.isSublang_attach r₄
    if h: r₁ ⊆ r₃ ∧ r₂ ⊆ r₄
    then
      return isTrue (concat_sub h.left h.right)
    else
      none -- this part is non-trivial

  | union r₁ r₂, r₃ => do
    let l ← r₁.isSublang_attach r₃
    let r ← r₂.isSublang_attach r₃
    return decidable_of_iff (r₁ ⊆ r₃ ∧ r₂ ⊆ r₃) (by
      exact Iff.symm union_sub_iff
    )
  | r₁, union r₂ r₃ =>
    match r₁.isSublang_attach r₂, r₁.isSublang_attach r₃ with
    | some (isTrue h), _ => some <| isTrue (by
      apply trans r₂
      · exact h
      · exact sub_union_left
    )
    | _, some (isTrue h) => some <| isTrue (by
      apply trans r₃
      · exact h
      · exact sub_union_right
    )
    | _, _ => none ------
  | star r₁, concat r₂ r₃ =>
    none
  | star r₁, star r₂ => do
    let t ← (r₁.isSublang_attach (star r₂))
    return decidable_of_iff (r₁ ⊆ star r₂) (by
      constructor
      · intro hsub
        apply trans (r₂.star.star)
        · exact star_sub_star hsub
        · exact star_star_sub_star
      · intro hsub
        apply trans r₁.star
        · apply sub_star_self
        · exact hsub
    )
  | star _, char _ => some <| isFalse (not_star_sub_char)

def isSublang (r₁ r₂: Regex): Option Bool :=
  Option.map (@Decidable.decide (r₁ ⊆ r₂)) (isSublang_attach r₁ r₂)

/--
  Simplifies a regular expression
  in a manner that preserves the language that this expression accepts.
-/
def simp_attach : (r: Regex) → {r': Regex // r ≈ r'}
  | empty => ⟨empty, by simp⟩
  | char c => ⟨char c, by simp⟩
  | null => ⟨null, by simp⟩
  | star r => match r.simp_attach with
    | ⟨null, h⟩ =>
      ⟨null, by
        constructor
        · refine star_sub_null_iff.mpr ?_
          exact h.left
        · exact null_sub_star r
      ⟩  -- ε* = ε
    | ⟨empty, h⟩ =>
      ⟨null, by
        constructor
        · refine star_sub_null_iff.mpr ?_
          apply trans empty
          exact h.left
          exact sub_empty null
        · exact null_sub_star r
      ⟩
     -- ∅* = ε

    | ⟨star r₂, h⟩ =>
      ⟨star r₂, by
        constructor
        · apply trans r₂.star.star
          · refine star_sub_star ?_
            exact h.left
          · exact star_star_sub_star
        · refine star_sub_star ?_
          apply trans r₂.star
          · exact sub_star_self r₂
          · exact h.right
      ⟩ -- r** = r*
    | ⟨r', h⟩ => ⟨star r', by
      constructor <;> refine star_sub_star ?_
      · exact h.left
      · exact h.right
    ⟩
  | union r₁ r₂ =>
    match r₁.simp_attach, r₂.simp_attach with
      | ⟨r, h₁⟩, ⟨empty, h₂⟩ => ⟨r, by
        simp_all [equiv_def, union_sub_iff]
        · constructor
          · apply trans empty
            · assumption
            · exact sub_empty r
          · apply trans r₁
            · exact h₁.right
            · exact sub_union_left
      ⟩
      | ⟨empty, h₂⟩, ⟨r, h₁⟩ => ⟨r, by
        simp_all [equiv_def, union_sub_iff]
        · constructor
          · apply trans empty
            · assumption
            · exact sub_empty r
          · apply trans r₂
            · exact h₁.right
            · exact sub_union_right
      ⟩
      | ⟨star r', h₁⟩, ⟨null, h₂⟩ => ⟨star r', by
        simp_all [equiv_def, union_sub_iff]
        constructor
        · apply trans null
          · exact h₂.left
          · exact null_sub_star r'
        · apply trans r₁
          · exact h₁.right
          · exact sub_union_left
      ⟩
      | ⟨null, h₁⟩, ⟨star r', h₂⟩ => ⟨star r', by
        simp_all [equiv_def, union_sub_iff]
        constructor
        · apply trans null
          · exact h₁.left
          · exact null_sub_star r'
        · apply trans r₂
          · exact h₂.right
          · exact sub_union_right
      ⟩
      | ⟨union r₁' r₂', h₁⟩, ⟨r₃', h₂⟩ => ⟨union r₁' (union r₂' r₃'), by
        apply equiv_trans _ ((r₁'.union r₂').union r₂)
        · exact equiv_imp_union_equiv_left h₁
        apply equiv_trans _ ((r₁'.union r₂').union r₃')
        · exact equiv_imp_union_equiv_right h₂
        constructor
        · exact union_assocr
        · exact union_assocl
      ⟩
      | ⟨r₁', h₁⟩, ⟨r₂', h₂⟩ => match r₁'.isSublang_attach r₂' with
        | some (isTrue h₃) => ⟨r₂', by
          apply equiv_trans _ (r₁'.union r₂')
          · exact union_equiv_of_left_equiv_and_right_equiv h₁ h₂
          · constructor
            · exact union_sub h₃ fun ⦃s⦄ a => a
            · exact sub_union_right
        ⟩
        | _ => match r₂'.isSublang_attach r₁' with
          | some (isTrue h₄) => ⟨r₁', by
            apply equiv_trans _ (r₁'.union r₂')
            · exact union_equiv_of_left_equiv_and_right_equiv h₁ h₂
            · constructor
              · exact union_sub (fun ⦃s⦄ a => a) h₄
              · exact sub_union_left
          ⟩
          | _ => ⟨union r₁' r₂', by
            exact union_equiv_of_left_equiv_and_right_equiv h₁ h₂
          ⟩

  | concat r₁ r₂ =>
    match r₁.simp_attach, r₂.simp_attach with
      | ⟨empty, h₁⟩, ⟨_, h₂⟩ => ⟨empty, by simp_all [equiv_def]⟩
      | ⟨_, h₁⟩, ⟨empty, h₂⟩ => ⟨empty, by simp_all [equiv_def]⟩
      | ⟨null, h₁⟩, ⟨r, h₂⟩ => ⟨r, by
        apply equiv_trans _ r₂ _ ?_ h₂
        apply equiv_trans _ (null.concat r₂) _
        · exact equiv_imp_concat_equiv_left h₁
        · refine null_concat_equiv_iff.mpr ?_
          exact equiv_refl _
      ⟩
      | ⟨r, h₁⟩, ⟨null, h₂⟩ => ⟨r, by
        apply equiv_trans _ r₁ _ ?_ h₁
        refine equiv_concat_null_iff.mp ?_
        exact equiv_imp_concat_equiv_right h₂
      ⟩
      | ⟨star r₁', h₁⟩, ⟨star r₂', h₂⟩ =>
        if heq: r₁' = r₂' then
          ⟨star r₁', by
            subst heq
            apply equiv_trans _ (r₁'.star.concat r₁'.star)
            · exact concat_equiv_of_left_equiv_and_right_equiv h₁ h₂
            constructor
            · exact star_concat_star_sub_self
            · refine null_concat_sub_iff.mp ?_
              refine concat_sub ?_ fun ⦃s⦄ a => a
              exact null_sub_star r₁'
          ⟩
        else
          ⟨concat (star r₁') (star r₂'), by
            exact concat_equiv_of_left_equiv_and_right_equiv h₁ h₂
          ⟩
      | ⟨concat r₁' r₂', h₁⟩, ⟨r₃', h₂⟩ => ⟨concat r₁' (concat r₂' r₃'), by
        apply equiv_trans _ (concat (concat r₁' r₂') r₃')
        · exact concat_equiv_of_left_equiv_and_right_equiv h₁ h₂
        constructor
        · exact concat_assocr
        · exact concat_assocl
      ⟩
      | ⟨r₁', h₁⟩, ⟨r₂', h₂⟩ => ⟨concat r₁' r₂', by
        exact concat_equiv_of_left_equiv_and_right_equiv h₁ h₂
      ⟩

def simp : Regex → Regex := fun r => r.simp_attach.val

theorem simp_sub : simp r ⊆ r := r.simp_attach.property.right

theorem sub_simp : r ⊆ simp r := r.simp_attach.property.left

theorem simp_equiv : r ≈ simp r := r.simp_attach.property

@[simp]
theorem simp_matches_iff {r: Regex} {s: String} : r.simp.Matches s ↔ r.Matches s := by
  constructor
  · exact @simp_sub r s
  · exact @sub_simp r s

end Regex
