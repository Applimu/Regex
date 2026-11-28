/-
  Contains loads of theorems about how regular expressions match strings.
  The statement that the string `s` matches the regular expression `r` is stated as
  `r.Matches s`.

  Also contains...
    - Definition for sublanguages
    - `Decidable` instances for `null ⊆ r`, `r ⊆ null`, `r ⊆ empty`, and `char c ⊆ r`
    - Definition for equal languages (the equality relation on `Regex` is not
        the real equality relation for regular languages)
-/
import Regex.Defs
import Regex.String

namespace Regex

/--
  There exists a proof of this proposition iff the provided string is a member of
  the regular language given by the regex.
-/
inductive Matches: Regex → String → Prop where
  | char c: Matches (char c) (String.singleton c)
  | left s {r₁} r₂: Matches r₁ s → Matches (union r₁ r₂) s
  | right s r₁ {r₂}: Matches r₂ s → Matches (union r₁ r₂) s
  | concat {s₁ s₂: String} r₁ r₂: Matches r₁ s₁ → Matches r₂ s₂ → Matches (concat r₁ r₂) (s₁ ++ s₂)
  | star_cons s₁ s₂ r: Matches (r.star) s₁ → Matches r s₂ → Matches (star r) (s₂ ++ s₁)
  | star_null r: Matches (Regex.star r) ""
  | null : Matches null ""


theorem null_matches_imp_eq_empty {x}: Matches null x → x = "" := by
  intro h
  cases h
  rfl

@[simp]
theorem null_matches_iff_eq_empty {x}: Matches null x ↔ x = "" := by
  constructor
  · exact null_matches_imp_eq_empty
  · intro rfl
    exact Matches.null

@[simp]
theorem not_empty_matches : ¬ Matches empty s := by
  intro h
  cases h

theorem char_matches_imp_eq_char {x c}: Matches (char c) x → x = String.singleton c := by
  intro h
  cases h
  rfl

@[simp]
theorem char_matches_iff_eq_char {s: String} {c: Char}: Matches (char c) s ↔ s = String.singleton c := by
  constructor
  · intro h
    cases h
    rfl
  · intro heq
    subst heq
    exact Matches.char c


@[simp]
theorem not_char_matches_null {c}: ¬Matches null (String.singleton c) := by
  intro n
  generalize heq: String.singleton c = sc at n
  cases n
  exact String.singleton_ne_empty heq


@[simp]
theorem not_empty_matches_char {c}: ¬Matches (char c) "" := by
  intro h
  generalize heq: "" = e at h
  cases h
  exact String.singleton_ne_empty (heq.symm)

@[simp]
theorem union_matches_iff {r₁ r₂} {s}: Matches (union r₁ r₂) s ↔ (Matches r₁ s ∨ Matches r₂ s) := by
  constructor
  · rintro (⟨h₁⟩ | ⟨h₂⟩)
    · left
      assumption
    · right
      assumption
  · rintro (h₁ | h₂)
    · apply Matches.left
      assumption
    · apply Matches.right
      assumption

@[simp]
theorem concat_matches_iff {r₁ r₂} {s}: Matches (concat r₁ r₂) s ↔ ∃s₁ s₂, s₁ ++ s₂ = s ∧ Matches r₁ s₁ ∧ Matches r₂ s₂ := by
  constructor
  · intro hs
    cases hs
    case concat s₁ s₂ hs₁ hs₂ =>
    exists s₁, s₂
  · rintro ⟨s₁, s₂, rfl, hs₁, hs₂⟩
    exact Matches.concat r₁ r₂ hs₁ hs₂



/--
  A regular language `r₁` is a subset of another languge `r₂` if whenever
  `s` matches `r₁`, then it matches `r₂`
-/
def sublang (r₁ r₂: Regex): Prop := ∀⦃s: String⦄, r₁.Matches s → r₂.Matches s

instance : HasSubset Regex where
  Subset := Regex.sublang

theorem sublang_def (r₁ r₂: Regex): r₁ ⊆ r₂ ↔ ∀s, r₁.Matches s → r₂.Matches s := Iff.rfl

@[simp]
theorem refl (r: Regex): r ⊆ r := fun _ => id

theorem trans {r₁ r₃: Regex} (r₂: Regex) : r₁ ⊆ r₂ → r₂ ⊆ r₃ → r₁ ⊆ r₃ :=  by
  intro h₁ h₂ s matches_r₁
  exact h₂ (h₁ matches_r₁)

@[simp]
theorem sub_empty r: empty ⊆ r := by
  intro s empty_matches
  nomatch empty_matches


def no_confusion_char {x c₁ c₂}: c₁ ≠ c₂ → x ⊆ (char c₁) → x ⊆ (char c₂) → x ⊆ empty := by
  intro hneq sub₁ sub₂ s x_matches
  obtain rfl := char_matches_imp_eq_char (sub₁ x_matches)
  obtain k := char_matches_imp_eq_char (sub₂ x_matches)
  obtain rfl := String.singleton_inj  k
  exact False.elim (hneq rfl)



theorem no_confusion_null {x c}: x ⊆ null → x ⊆ (char c) → x ⊆ empty := by
  intro sub_null sub_c s mx
  replace sub_null := null_matches_imp_eq_empty (sub_null mx)
  replace sub_c := char_matches_imp_eq_char (sub_c mx)
  subst sub_null
  exfalso
  exact String.singleton_ne_empty (sub_c.symm)

@[simp]
theorem null_sub_iff : null ⊆ r ↔ r.Matches "" := by
  constructor
  · intro h
    exact h (Matches.null)
  · intro k s hs
    simp at hs
    subst hs
    exact k


@[simp]
theorem not_null_sublang_char {c: Char}: ¬null ⊆ (char c) := by
  intro n
  have := @n "" (Matches.null)
  exact not_empty_matches_char this

@[simp]
theorem char_sub_iff {c}: char c ⊆ r ↔ r.Matches (String.singleton c) := by
  simp [sublang_def]

theorem char_sub_char {c₁ c₂}: (char c₁) ⊆ (char c₂) → c₁ = c₂ := by
  intro h
  have : (char c₂).Matches (String.singleton c₁) := by
    apply h
    exact Matches.char c₁
  have := char_matches_imp_eq_char this
  exact String.singleton_inj this

@[simp]
theorem not_char_sub_empty {c}: ¬ char c ⊆ empty := by
  intro h
  replace h := h (Matches.char c)
  nomatch h


-- union axioms:
-- "union is the smallest set such that it contains all of x and y"
theorem sub_union_left {x y}: x ⊆ (union x y) := by
  intro s smx
  exact Matches.left s y smx

theorem sub_union_right {x y}: y ⊆ (union x y) := by
  intro s smx
  exact Matches.right s x smx

theorem union_sub {x y z}: x ⊆ z → y ⊆ z → (union x y) ⊆ z := by
  intro hxz hyz s smxy
  cases smxy
  case left smx =>
    exact hxz smx
  case right smy =>
    exact hyz smy

@[simp]
theorem union_sub_iff : (union r₁ r₂) ⊆ r₃ ↔ (r₁ ⊆ r₃ ∧ r₂ ⊆ r₃) := by
  constructor
  · intro h
    constructor
    · exact trans (r₁.union r₂) sub_union_left h
    · exact trans (r₁.union r₂) sub_union_right h
  · intro ⟨h₁, h₂⟩
    exact union_sub h₁ h₂

@[simp]
theorem char_sub_union_iff {c} {r₁ r₂}: char c ⊆ union r₁ r₂ ↔ char c ⊆ r₁ ∨ char c ⊆ r₂ := by
  simp only [char_sub_iff, union_matches_iff]

theorem union_assocl : (union r₁ (union r₂ r₃)) ⊆ union (union r₁ r₂) r₃ := by
  simp [union_sub_iff]
  constructor
  · apply trans (r₁.union r₂)
    exact sub_union_left
    exact sub_union_left
  constructor
  · apply trans (r₁.union r₂)
    exact sub_union_right
    exact sub_union_left
  · exact sub_union_right

theorem union_assocr : (union (union r₁ r₂) r₃) ⊆ union r₁ (union r₂ r₃) := by
  simp [union_sub_iff]
  constructor
  constructor
  · exact sub_union_left
  · apply trans (r₂.union r₃)
    exact sub_union_left
    exact sub_union_right
  · apply trans (r₂.union r₃)
    exact sub_union_right
    exact sub_union_right

  -- concat axioms:
  -- Concat is an associative unital monoidal product
def concat_sub {x y z w}:
  x ⊆ z → y ⊆ w → (concat x y) ⊆ (concat z w) := by
  intro hxz hyw s smxy
  cases smxy
  case concat s₁ s₂ s₁mx s₂my =>
  exact Matches.concat z w (hxz s₁mx) (hyw s₂my)

def concat_null_right y: (concat y null) ⊆ y := by
  intro s smyn
  rcases smyn
  case concat x₁ s₂ s₁mx s₂my =>
  cases s₂my
  rw [String.append_empty]
  assumption

def null_concat_right y: y ⊆ (concat y null) := by
  intro s smy
  rw [← @String.append_empty s]
  refine Matches.concat y null smy Matches.null

def concat_null_left y: (concat null y) ⊆ y := by
  intro s smny
  cases smny; case concat s₁ s₂ smn smy =>
  cases smn
  rw [String.empty_append]
  assumption

def null_concat_left y: y ⊆ (concat null y) := by
  intro s smy
  rw [← @String.empty_append s]
  refine Matches.concat null y ?_ smy
  exact Matches.null

def concat_assocl {x y z}: (concat x (concat y z)) ⊆ (concat (concat x y) z) := by
  intro s smxyz
  rcases smxyz
  case concat s₁ s₂ s₁mx s₂mxy =>
  cases s₂mxy
  case concat s₂ s₃ s₂my s₃mz =>
  rw [← String.append_assoc]
  refine Matches.concat (x.concat y) z ?_ s₃mz
  exact Matches.concat x y s₁mx s₂my

def concat_assocr {x y z}: (concat (concat x y) z) ⊆ (concat x (concat y z)) := by
  intro s smxyz
  rcases smxyz
  case concat s₁ s₂ s₁mxy s₂mz =>
  cases s₁mxy
  case concat s₂ s₃ s₂my s₃mz =>
  rw [String.append_assoc]
  refine Matches.concat x (y.concat z) s₂my ?_
  exact Matches.concat y z s₃mz s₂mz

@[simp]
def concat_empty {x}: (concat x empty) ⊆ empty := by
  intro s h
  nomatch h

@[simp]
def empty_concat {x}: (concat empty x) ⊆ empty := by
  intro s h
  nomatch h

theorem null_sub_concat_imp_null_sub_left: null ⊆ concat r₁ r₂ → null ⊆ r₁ := by
  intro h₁₂
  intro s hs
  cases hs
  have := @h₁₂ "" Matches.null
  generalize he: "" = e at this
  cases this
  case null.concat s₁ s₂ h₁ h₂ =>
    rw [← he]
    rw [Eq.comm, String.append_eq_empty_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h₁

theorem null_sub_concat_imp_null_sub_right: null ⊆ concat r₁ r₂ → null ⊆ r₂ := by
  intro h₁₂
  intro s hs
  cases hs
  have := @h₁₂ "" Matches.null
  generalize he: "" = e at this
  cases this
  case null.concat s₁ s₂ h₁ h₂ =>
    rw [← he]
    rw [Eq.comm, String.append_eq_empty_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h₂

@[simp]
theorem null_sub_concat_iff : null ⊆ concat r₁ r₂ ↔ (null ⊆ r₁ ∧ null ⊆ r₂) := by
  constructor
  · intro h
    constructor
    · exact null_sub_concat_imp_null_sub_left h
    · exact null_sub_concat_imp_null_sub_right h
  · intro ⟨h₁, h₂⟩
    intro s hs
    cases hs
    replace h₁ := h₁ Matches.null
    replace h₂ := h₂ Matches.null
    rw [← @String.append_empty ""]
    exact Matches.concat r₁ r₂ h₁ h₂

@[simp]
theorem concat_sub_empty_iff : concat r₁ r₂ ⊆ empty ↔ (r₁ ⊆ empty ∨ r₂ ⊆ empty) := by
  constructor
  · intro h
    apply Classical.or_iff_not_imp_left.mpr
    intro nr
    simp [Subset, sublang] at nr
    obtain ⟨s, hs₁⟩ := nr
    intro t ht₂
    have := @h (s ++ t) (Matches.concat r₁ r₂ hs₁ ht₂)
    nomatch this
  · rintro (h₁ | h₂) s hs <;> cases hs
    case concat s₁ s₂ hs₁ hs₂ =>
      nomatch h₁ hs₁
    case concat s₁ s₂ hs₁ hs₂ =>
      nomatch h₂ hs₂



  -- Kleene star axioms
  --  *a = ε|aa*
def star_sub_star {x y}: x ⊆ y → (star x) ⊆ (star y) := by
  intro hxy s smstarx
  generalize hxstar: x.star = xstar at smstarx
  induction smstarx <;> try contradiction
  case star_cons s₁ s₂ r h₁ h₂ ih₁ ih₂ =>
    simp_all
    subst hxstar
    clear ih₂
    exact Matches.star_cons s₁ s₂ y ih₁ (hxy h₂)
  case star_null r =>
    exact Matches.star_null y




@[simp]
theorem not_star_sub_empty {r: Regex}: ¬r.star ⊆ empty := by
  intro h
  replace h := h (Matches.star_null _)
  nomatch h

@[simp]
def null_sub_star x: null ⊆ (star x) := by
  intro s smn
  cases smn
  exact Matches.star_null x

def concat_star_sub_star {x}: (concat x (star x)) ⊆ (star x) := by
  intro s xxstarms
  cases xxstarms
  case concat s₁ s₂ h₁ h =>
    exact Matches.star_cons s₂ s₁ x h h₁

def star_sub_null_union_concat {x}: (star x) ⊆ (union null (concat x (star x))) := by
  intro s xstarms
  cases xstarms
  case star_cons s₁ s₂ h₁ h₂ =>
    apply Matches.right
    exact Matches.concat x x.star h₂ h₁
  case star_null =>
    apply Matches.left
    exact Matches.null


theorem star_concat_sub_star {x}: (concat (star x) x) ⊆ (star x) := by
  intro s h
  cases h
  case concat s₁ s₂ h₁ h₂ =>
  generalize heq: x.star = x' at h₁
  induction h₁ <;> try contradiction
  case star_cons s₃ s₄ r h₃ h₄ ih₁ ih₂ =>
    replace heq: x = r := star.inj heq
    subst heq
    replace ih₁ := ih₁ rfl
    clear ih₂
    rw [String.append_assoc]
    exact Matches.star_cons (s₃ ++ s₂) s₄ x ih₁ h₄
  case star_null r =>
    replace heq: x = r := star.inj heq
    subst heq
    rw [String.empty_append, ← @String.append_empty s₂]
    refine Matches.star_cons "" s₂ x ?_ h₂
    exact Matches.star_null x

theorem star_concat_star_sub_self {x}: (concat (star x) (star x)) ⊆ (star x) := by
  intro s h
  cases h
  case concat s₁ s₃ h₁ h₂ =>
  generalize hx': x.star = x' at *
  induction h₁ <;> try contradiction
  case star_cons s₁ s₂ r ha hb ih₁ ih₂ =>
    replace hx' := star.inj hx'
    subst hx'
    clear ih₂
    replace ih₁ := ih₁ rfl h₂
    rw [String.append_assoc]
    exact Matches.star_cons (s₁ ++ s₃) s₂ x ih₁ hb
  case star_null r =>
    replace hx' := star.inj hx'
    subst hx'
    exact h₂

theorem star_star_sub_star {x}: (star (star x)) ⊆ (star x) := by
  intro s x''ms
  generalize h: x.star.star = x'' at x''ms
  induction x''ms <;> try contradiction
  case star_cons s₁ s₂ r h₁ h₂ ih₁ ih₂ =>
    replace h := star.inj h
    subst h
    clear ih₂
    replace ih₁ := ih₁ rfl
    generalize  hx' : x.star = x at h₂
    cases h₂ <;> try contradiction
    case star_cons s₂ s₃ h₂ h₃ ih =>
      replace hx' := star.inj hx'
      subst hx'
      rw [String.append_assoc]
      refine Matches.star_cons (s₂ ++ s₁) s₃ x ?_ ih
      apply star_concat_star_sub_self
      exact Matches.concat x.star x.star h₃ ih₁
    case star_null r =>
      replace hx' := star.inj hx'
      subst hx'
      exact ih₁
  case star_null r =>
    exact Matches.star_null x


theorem sub_star_self (r: Regex): r ⊆ r.star := by
  intro s hs
  rw [← @String.append_empty s]
  apply Matches.star_cons "" s
  exact Matches.star_null r
  exact hs


-- More unions stuff

theorem union_sub_union {x y z w}: x ⊆ z → y ⊆ w → (union x y) ⊆ (union z w) := by
  intro h₁ h₂
  apply union_sub
  apply trans z
  assumption
  exact sub_union_left
  apply trans w
  assumption
  exact sub_union_right

theorem union_emptyl {x} y: x ⊆ empty → (union x y) ⊆ y := by
  intro h
  apply union_sub
  apply trans empty h
  exact sub_empty y
  exact refl y

theorem union_emptyr x {y}: y ⊆ empty → (union x y) ⊆ x := by
  intro h
  apply union_sub
  exact refl x
  apply trans empty h
  exact sub_empty x

theorem union_comm : (union x y) ⊆ (union y x) := by
  apply union_sub
  exact sub_union_right
  exact sub_union_left

@[simp]
theorem null_sub_union_iff : null ⊆ (union r₁ r₂) ↔ (null ⊆ r₁ ∨ null ⊆ r₂) := by
  constructor
  · intro h
    replace h := h Matches.null
    cases h
    case mp.left h =>
      left
      intro _ k
      cases k
      exact h
    case mp.right h =>
      right
      intro _ k
      cases k
      exact h
  · intro h
    cases h
    case inl h =>
      apply trans r₁ h
      exact sub_union_left
    case inr h =>
      apply trans r₂ h
      exact sub_union_right


@[simp]
instance null_sub_decidable: {r: Regex} → Decidable (null ⊆ r)
  | .char c => isFalse (not_null_sublang_char)
  | .star r => isTrue (null_sub_star r)
  | .union r₁ r₂ =>
    have : Decidable (null ⊆ r₁) := null_sub_decidable
    have : Decidable (null ⊆ r₂) := null_sub_decidable
    decidable_of_iff' (null ⊆ r₁ ∨ null ⊆ r₂) (null_sub_union_iff)
  | .concat r₁ r₂ =>
    have : Decidable (null ⊆ r₁) := null_sub_decidable
    have : Decidable (null ⊆ r₂) := null_sub_decidable
    decidable_of_iff' (null ⊆ r₁ ∧ null ⊆ r₂) (@null_sub_concat_iff r₁ r₂)
  | .null => isTrue (Regex.refl null)
  | .empty => isFalse (by
    intro k
    nomatch k (Matches.null)
  )

@[simp]
theorem decide_null_sub_eq_isNullable {r} : decide (null ⊆ r) = isNullable r := by
  induction r <;> (try (simp_all [decide, null_sub_decidable, isNullable]; done))
  case union r₁ r₂ ih₁ ih₂ =>
    dsimp
    rw [← ih₁, ← ih₂, ← Bool.decide_or, decide_eq_decide]
    exact null_sub_union_iff
  case concat r₁ r₂ ih₁ ih₂ =>
    dsimp
    rw [← ih₁, ← ih₂, ← Bool.decide_and, decide_eq_decide]
    exact null_sub_concat_iff



instance sub_empty_decidable : {r: Regex} → Decidable (r ⊆ empty)
  | empty => isTrue (refl empty)
  | concat r₁ r₂ =>
    let : Decidable (r₁ ⊆ empty) := sub_empty_decidable
    let : Decidable (r₂ ⊆ empty) := sub_empty_decidable
    decidable_of_iff' (r₁ ⊆ empty ∨ r₂ ⊆ empty) concat_sub_empty_iff
  | union r₁ r₂ =>
    let : Decidable (r₁ ⊆ empty) := sub_empty_decidable
    let : Decidable (r₂ ⊆ empty) := sub_empty_decidable
    decidable_of_iff' (r₁ ⊆ empty ∧ r₂ ⊆ empty) union_sub_iff
  | null => isFalse (of_decide_eq_false rfl) -- haha
  | star _ => isFalse not_star_sub_empty
  | char _ => isFalse not_char_sub_empty




@[simp]
theorem not_star_sub_char {c: Char} {r: Regex}: ¬star r ⊆ char c := by
  intro h
  replace h := h (Matches.star_null r)
  apply not_empty_matches_char h


@[simp]
theorem concat_sub_null_iff {r₁ r₂: Regex}: (concat r₁ r₂ ⊆ null) ↔ (r₁ ⊆ empty ∨ r₂ ⊆ empty ∨ (r₁ ⊆ null ∧ r₂ ⊆ null)) where
  mp h := by
    rw [← or_assoc]
    apply Decidable.or_iff_not_imp_left.mpr
    intro non_mt
    replace non_mt := not_or.mp non_mt
    simp [Subset, sublang] at non_mt
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := non_mt
    dsimp [Subset, sublang]
    apply forall_and.mp
    intro s
    constructor
    · intro hs₁
      suffices s = "" by
        subst this
        exact Matches.null
      have := h (Matches.concat r₁ r₂ hs₁ hx₂)
      simp at this
      exact this.left
    · intro hs₂
      suffices s = "" by
        subst this
        exact Matches.null
      have := h (Matches.concat r₁ r₂ hx₁ hs₂)
      simp at this
      exact this.right
  mpr h := by
    rcases h with (r₁_mt | r₂_mt | r₁r₂_sub_null)
    case inl =>
      intro s hs
      cases hs
      case concat s _ hs _ =>
        have := r₁_mt hs
        contradiction
    case inr.inl =>
      intro s hs
      cases hs
      case concat _ s _ hs =>
        have := r₂_mt hs
        contradiction
    case inr.inr =>
      intro s hs
      cases hs
      case concat s₁ s₂ hs₁ hs₂ =>
        replace hs₁ := r₁r₂_sub_null.left hs₁
        replace hs₂ := r₁r₂_sub_null.right hs₂
        obtain rfl := null_matches_imp_eq_empty hs₁
        obtain rfl := null_matches_imp_eq_empty hs₂
        rw [String.append_empty]
        exact Matches.null

theorem star_sub_null_imp {r: Regex} (h: star r ⊆ null): (r ⊆ null) := by
  intro s hs
  apply h
  rw [← @String.append_empty s]
  refine Matches.star_cons "" s r ?_ hs
  exact Matches.star_null r

@[simp]
theorem star_sub_null_iff {r: Regex}: (star r ⊆ null) ↔ (r ⊆ null) where
  mp h := star_sub_null_imp h
  mpr h s hs := by
    generalize hr': r.star = r' at *
    induction hs generalizing r <;> simp_all
    case star_cons s₁ s₂ r'' hs₁ hs₂ hmt ih =>
      subst hr'
      replace hmt := hmt h rfl
      subst hmt
      refine ⟨?_, rfl⟩
      have := h hs₂
      simpa using this




instance sub_null_decidable : {r: Regex} → Decidable (r ⊆ null)
  | empty => isTrue (sub_empty null)
  | .char c => isFalse (by
    intro k
    have := null_matches_imp_eq_empty $ k (Matches.char c)
    apply String.singleton_ne_empty this
  )
  | .null => isTrue (refl null)
  | .concat r₁ r₂ =>
    have := @sub_null_decidable r₁
    have := @sub_null_decidable r₂
    decidable_of_iff' _ concat_sub_null_iff
  | .union r₁ r₂ =>
    have := @sub_null_decidable r₁
    have := @sub_null_decidable r₂
    decidable_of_iff' (r₁ ⊆ null ∧ r₂ ⊆ null) union_sub_iff
  | .star r =>
    have := @sub_null_decidable r
    decidable_of_iff' (r ⊆ null) star_sub_null_iff





abbrev equiv (r₁ r₂: Regex): Prop := r₁ ⊆ r₂ ∧ r₂ ⊆ r₁

instance : Setoid Regex where
  r := equiv
  iseqv := {
    refl := fun r => ⟨refl r, refl r⟩
    symm := fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩
    trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨trans _ h₁ h₃, trans _ h₄ h₂⟩
  }

theorem equiv_def (r₁ r₂: Regex): (r₁ ≈ r₂) ↔ (r₁ ⊆ r₂ ∧ r₂ ⊆ r₁) := Iff.rfl

@[simp]
theorem equiv_refl (r: Regex): r ≈ r := Setoid.refl _

theorem equiv_symm (r₁ r₂: Regex): r₁ ≈ r₂ → r₂ ≈ r₁ := Setoid.symm

theorem equiv_trans (r₁ r₂ r₃: Regex) : r₁ ≈ r₂ → r₂ ≈ r₃ → r₁ ≈ r₃ := @Setoid.trans Regex _ r₁ r₂ r₃

@[simp]
theorem null_concat_sub_iff : null.concat r₁ ⊆ r₂ ↔ r₁ ⊆ r₂ := by
  constructor <;> simp [sublang_def]
  · intro h s hs
    apply h s "" s <;> simp [hs]
  · intro h s s₁ s₂ rfl rfl
    simp
    exact h s₂

@[simp]
theorem sub_null_concat_iff : r₁ ⊆ null.concat r₂ ↔ r₁ ⊆ r₂ := by
  constructor <;> simp [sublang_def]
  · intro h s hs
    obtain ⟨s₁, s₂, rfl, rfl, h⟩ := h s hs
    simp [h]
  · intro h s hs
    exists "", s, ?_, rfl
    exact h s hs

theorem equiv_imp_concat_equiv_left : r₁ ≈ r₂ → concat r₁ r₃ ≈ concat r₂ r₃ := by
  intro hequiv
  constructor
  · refine concat_sub ?_ fun ⦃s⦄ a => a
    · exact hequiv.left
  · refine concat_sub ?_ fun ⦃s⦄ a => a
    exact hequiv.right

theorem equiv_imp_concat_equiv_right : r₂ ≈ r₃ → concat r₁ r₂ ≈ concat r₁ r₃ := by
  intro hequiv
  constructor
  · refine concat_sub (fun ⦃s⦄ a => a) ?_
    exact hequiv.left
  · refine concat_sub (fun ⦃s⦄ a => a) ?_
    exact hequiv.right

theorem concat_equiv_of_left_equiv_and_right_equiv : r₁ ≈ r₂ → r₃ ≈ r₄ → concat r₁ r₃ ≈ concat r₂ r₄ := by
  intro h₁ h₂
  apply equiv_trans _ (concat r₁ r₄)
  · exact equiv_imp_concat_equiv_right h₂
  · exact equiv_imp_concat_equiv_left h₁

theorem equiv_imp_union_equiv_left : r₁ ≈ r₂ → union r₁ r₃ ≈ union r₂ r₃ := by
  intro hequiv
  constructor
  · refine union_sub_union ?_ fun ⦃s⦄ a => a
    · exact hequiv.left
  · refine union_sub_union ?_ fun ⦃s⦄ a => a
    exact hequiv.right

theorem equiv_imp_union_equiv_right : r₂ ≈ r₃ → union r₁ r₂ ≈ union r₁ r₃ := by
  intro hequiv
  constructor
  · refine union_sub_union (fun ⦃s⦄ a => a) ?_
    exact hequiv.left
  · refine union_sub_union (fun ⦃s⦄ a => a) ?_
    exact hequiv.right

theorem union_equiv_of_left_equiv_and_right_equiv : r₁ ≈ r₂ → r₃ ≈ r₄ → union r₁ r₃ ≈ union r₂ r₄ := by
  intro h₁ h₂
  apply equiv_trans _ (union r₁ r₄)
  · exact equiv_imp_union_equiv_right h₂
  · exact equiv_imp_union_equiv_left h₁

@[simp]
theorem null_concat_equiv_iff {r₁ r₂: Regex} : null.concat r₁ ≈ r₂ ↔ r₁ ≈ r₂ := by simp [equiv_def]

@[simp]
theorem equiv_null_concat_iff {r₁ r₂: Regex} : r₁ ≈ null.concat r₂ ↔ r₁ ≈ r₂ := by simp [equiv_def]


@[simp]
theorem concat_null_sub_iff {r₁ r₂: Regex} : r₁.concat null ⊆ r₂ ↔ r₁ ⊆ r₂ := by
  constructor <;> simp [sublang_def]

@[simp]
theorem sub_concat_null_iff {r₁ r₂: Regex} : r₁ ⊆ r₂.concat null ↔ r₁ ⊆ r₂ := by
  constructor <;> simp [sublang_def]


@[simp]
theorem concat_null_equiv_iff {r₁ r₂: Regex} : r₁.concat null ≈ r₂ ↔ r₁ ≈ r₂ := by simp [equiv_def]

@[simp]
theorem equiv_concat_null_iff {r₁ r₂: Regex} : r₁ ≈ r₂.concat null ↔ r₁ ≈ r₂ := by simp [equiv_def]


theorem not_null_sub_empty : ¬ null ⊆ empty := by decide

theorem sub_null_imp_empty_or_null (r: Regex) : r ⊆ null → r ⊆ empty ∨ null ⊆ r := by
  intro hr
  by_cases r.Matches ""
  case pos h =>
    right
    intro s hs
    simp at hs
    subst hs
    exact h
  case neg h =>
    left
    intro s hs
    simp
    specialize hr hs
    simp at hr
    subst hr
    exact h hs

theorem sub_char_imp_empty_or_char (r: Regex) {c: Char} : r ⊆ char c → r ⊆ empty ∨ char c ⊆ r := by
  intro hr
  by_cases r.Matches (String.singleton c)
  case pos h =>
    right
    intro s hs
    simp at hs
    subst hs
    exact h
  case neg h =>
    left
    intro s hs
    simp
    specialize hr hs
    simp at hr
    subst hr
    exact h hs

theorem concat_sub_char_iff_sub_null (hr₁: r₁ ⊆ null) : (r₂ ⊆ char c ∨ r₁ ⊆ empty) ↔ (concat r₁ r₂ ⊆ char c) := by
  have : r₁ ⊆ empty ∨ null ⊆ r₁ := sub_null_imp_empty_or_null r₁ hr₁
  rcases this with hr₁ | hr₁'
  · constructor
    · intro _
      apply trans empty
      · refine concat_sub_empty_iff.mpr ?_
        exact Or.inl hr₁
      · exact sub_empty (char c)
    · intro _
      right
      exact hr₁
  · constructor
    rintro (hr₂ | bad)
    · apply trans (null.concat r₂)
      · exact concat_sub hr₁ fun ⦃s⦄ a => a
      · exact null_concat_sub_iff.mpr hr₂
    · exfalso
      apply not_null_sub_empty
      exact trans r₁ hr₁' bad
    · intro hsub
      left
      apply trans (null.concat r₂)
      · exact null_concat_left r₂
      · apply trans (r₁.concat r₂)
        · exact concat_sub hr₁' fun ⦃s⦄ a => a
        · exact trans (char c) hsub fun ⦃s⦄ a => a

theorem concat_sub_char_iff_sub_null' (hr₂: r₂ ⊆ null) : (r₁ ⊆ char c ∨ r₂ ⊆ empty) ↔ (concat r₁ r₂ ⊆ char c) := by
  have : r₂ ⊆ empty ∨ null ⊆ r₂ := sub_null_imp_empty_or_null r₂ hr₂
  rcases this with hr₂' | hr₂'
  · constructor
    · intro _
      apply trans empty
      · refine concat_sub_empty_iff.mpr ?_
        exact Or.inr hr₂'
      · exact sub_empty (char c)
    · intro _
      right
      exact hr₂'
  · constructor
    rintro (hr₁ | bad)
    · apply trans (r₁.concat null)
      · exact concat_sub (fun ⦃s⦄ a => a) hr₂
      · exact concat_null_sub_iff.mpr hr₁
    · exfalso
      apply not_null_sub_empty
      exact trans r₂ hr₂' bad
    · intro hsub
      left
      apply trans (r₁.concat null)
      · exact null_concat_right r₁
      · apply trans (r₁.concat r₂)
        · exact concat_sub (fun ⦃s⦄ a => a) hr₂'
        · exact trans (char c) hsub fun ⦃s⦄ a => a

@[simp]
theorem concat_sub_char_iff {r₁ r₂: Regex} (c: Char): (concat r₁ r₂ ⊆ char c) ↔
    (concat r₁ r₂ ⊆ empty) ∨ (r₁ ⊆ char c ∧ r₂ ⊆ null) ∨ (r₂ ⊆ char c ∧ r₁ ⊆ null) where
  mp := by
    intro h_concat
    apply Classical.byContradiction
    intro H
    simp only [concat_sub_empty_iff, not_or, not_and] at H
    obtain ⟨⟨r₁_nmt, r₂_nmt⟩, h₁, h₂⟩ := H
    by_cases r₁ ⊆ null
    case pos hr₁ =>
      rw [← concat_sub_char_iff_sub_null hr₁] at h_concat
      simp_all
    case neg hr₁ =>
    by_cases r₂ ⊆ null
    case pos hr₂ =>
      rw [← concat_sub_char_iff_sub_null' hr₂] at h_concat
      simp_all
    case neg hr₂ =>
      simp_all
      simp [sublang_def] at r₁_nmt r₂_nmt
      obtain ⟨s₁, hs₁⟩ := r₁_nmt
      obtain ⟨s₂, hs₂⟩ := r₂_nmt
      have := h_concat (Matches.concat r₁ r₂ hs₁ hs₂)
      simp at this
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this
      · apply hr₁
        intro s hs
        simp
        specialize h_concat (Matches.concat r₁ r₂ hs hs₂)
        simp only [char_matches_iff_eq_char, String.append_eq_singleton_iff] at h_concat
        simp at h_concat
        exact h_concat
      · apply hr₂
        intro s hs
        simp
        specialize h_concat (Matches.concat r₁ r₂ hs₁ hs)
        simp only [char_matches_iff_eq_char, String.append_eq_left_iff] at h_concat
        exact h_concat

  mpr := by
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · apply trans empty
      · exact trans empty h fun ⦃s⦄ a => a
      · exact sub_empty (char c)
    · apply trans ((char c).concat null)
      · refine concat_sub h₁ h₂
      · exact concat_null_sub_iff.mpr fun ⦃s⦄ a => a
    · apply trans (null.concat (char c))
      · exact concat_sub h₂ h₁
      · exact concat_null_left (char c)


theorem join_append_equiv : join (l₁ ++ l₂) ≈ concat (join l₁) (join l₂) := by
  by_cases l₁ = []
  case pos heq =>
    subst heq
    simp
  case neg hneq₁ =>
  by_cases l₂ = []
  case pos heq =>
    subst heq
    simp
  case neg hneq₂ =>

  induction l₁ <;> try simp_all
  case cons r l₁' ih =>
    constructor <;> intro s hs <;> by_cases l₁' = []
    <;> simp_all <;> obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := hs
    · replace hs₂ := ih.left hs₂
      simp at hs₂
      obtain ⟨s₁', s₂', rfl, hs₁', hs₂'⟩ := hs₂
      exists s₁ ++ s₁', s₂'
      constructor
      · exact String.append_assoc
      constructor
      · exists s₁, s₁'
      · exact hs₂'
    · obtain ⟨s₁', s₂', rfl, hs₁', hs₂'⟩ := hs₁
      exists s₁', s₂' ++ s₂, ?_
      · exact Eq.symm String.append_assoc
      constructor
      · exact hs₁'
      · apply ih.right
        simp
        exists s₂', s₂



theorem equiv_fix_concat_self {r: Regex} : r ≈ r.fix_concat := by
  by_cases ∃r₁ r₂: Regex, r = r₁.concat r₂
  case neg hneq =>
    unfold fix_concat unjoin
    split
    case h_1 r₁ r₂ =>
      exfalso
      apply hneq
      exists r₁, r₂
    case h_2 =>
      simp
  case pos heq =>
    induction r <;> simp_all [fix_concat, unjoin]
    case concat r₁' r₂' ih₁ ih₂ =>
      apply equiv_trans _ _ _ ?_ (join_append_equiv).symm
      constructor <;> apply concat_sub <;> unfold unjoin <;> split <;> simp_all
      next r r₁₁ r₁₂ =>
        exact ih₁.left
      next r r₁₁ r₁₂ =>
        exact ih₂.left
      next r r₁₁ r₁₂ =>
        exact ih₁.right
      next r r₁₁ r₁₂ =>
        exact ih₂.right


theorem string_matches_self {s: String}: (string s).Matches s := by
  obtain ⟨l, rfl⟩ := String.exists_eq_ofList s
  unfold string
  induction l <;> simp_all
  case cons c l ih =>
    by_cases l = []
    case pos heq =>
      subst heq
      simp
      rfl
    case neg hneq =>
      simp [hneq]
      exists String.singleton c, String.ofList l
      constructor
      · apply Eq.trans
        exact String.ofList_append.symm
        rfl
      · exists rfl

@[simp]
theorem string_matches_iff : (string s).Matches s' ↔ s = s' := by
  constructor
  · intro hs
    simp [string] at hs
    apply String.toList_inj.mp
    rw [← @String.ofList_toList s'] at hs
    generalize s.toList = l, s'.toList = l' at *
    induction l generalizing l' <;> simp_all
    case cons c l ih =>
      by_cases l = []
      case pos heq =>
        subst heq
        simp_all
        rw [← String.toList_inj] at hs
        simp at hs
        exact hs.symm
      case neg hneq =>
        simp_all
        obtain ⟨s₁, s₂, heq, rfl, hs₂⟩ := hs
        rw [← String.toList_inj] at heq
        simp at heq
        subst heq
        refine (List.cons_inj_right c).mpr ?_
        apply ih
        simp [hs₂]
  · intro rfl
    exact string_matches_self






theorem star_matches_imp_exists_list {r} {s}: Matches r.star s → ∃l: List String, (∀sᵢ ∈ l, Matches r sᵢ) ∧ String.join l = s := by
  intro hs
  generalize hr: r.star = r_star at hs
  induction hs generalizing r <;> try simp_all
  case star_null r' =>
    subst hr
    exists []
    simp
  case star_cons ss s' r'' hss hs' ihss ihs' =>
    clear ihs'
    obtain ⟨lss, hlss, rfl⟩ := ihss
    obtain rfl := hr
    exists [s'] ++ lss
    constructor
    · intro sᵢ
      simp
      rintro (rfl | hmem)
      · exact hs'
      · apply hlss
        exact hmem
    · simp





theorem star_matches_iff {r} {s}: Matches r.star s ↔ ∃l: List String, (∀sᵢ ∈ l, Matches r sᵢ) ∧ String.join l = s := by
  constructor
  · exact star_matches_imp_exists_list
  · rintro ⟨l, hls, rfl⟩
    induction l
    simp [Matches.star_null]
    case cons s ls ih =>
      simp_all
      apply Matches.star_cons
      · assumption
      · exact hls.left


theorem star_matches_iff' {r} {s}: Matches r.star s ↔ ∃l: List String, (∀sᵢ ∈ l, Matches r sᵢ ∧ sᵢ ≠ "") ∧ String.join l = s := by
  constructor
  · intro h
    simp [star_matches_iff] at h
    obtain ⟨l, hls, rfl⟩ := h
    exists l.filter fun s => s ≠ ""
    constructor <;> simp
    intro sᵢ sᵢ_mem nh
    · exact ⟨hls sᵢ sᵢ_mem, nh⟩
    · induction l <;> simp_all [List.filter_cons]
      case cons s l ih =>
        split
        case isTrue heq =>
          subst heq
          simp [ih]
        case isFalse hneq =>
          simp [ih]
  · intro ⟨l, hls, heq⟩
    subst heq
    simp [star_matches_iff]
    exists l
    refine ⟨?_, rfl⟩
    intro sᵢ hsᵢ
    exact (hls sᵢ hsᵢ).left

theorem star_sub_concat_of_sub_left_and_right {r: Regex} : r.star ⊆ r₁ → r.star ⊆ r₂ → r.star ⊆ r₁.concat r₂ := by
  intro h₁ h₂
  apply trans (r.star.concat r.star)
  apply trans (r.star.concat null)
  · exact sub_concat_null_iff.mpr fun ⦃s⦄ a => a
  · refine concat_sub (fun ⦃s⦄ a => a) ?_
    exact null_sub_star r
  · exact concat_sub h₁ h₂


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


instance char_sub_decidable {c: Char}: {r: Regex} → Decidable (char c ⊆ r)
  | empty => isFalse (by simp)
  | char c' => decidable_of_iff (c = c') (by simp)
  | null => isFalse (by exact of_decide_eq_false rfl)
  | concat r₁ r₂ =>
    have := @char_sub_decidable c r₁
    have := @char_sub_decidable c r₂
    decidable_of_iff' ((null ⊆ r₁ ∧ char c ⊆ r₂) ∨ (char c ⊆ r₁ ∧ null ⊆ r₂)) (by
      simp [or_and_right, exists_or, and_assoc]
    )
  | union r₁ r₂ =>
    have := @char_sub_decidable c r₁
    have := @char_sub_decidable c r₂
    decidable_of_iff' (char c ⊆ r₁ ∨ char c ⊆ r₂) (by
      simp
    )
  | star r' =>
    have := @char_sub_decidable c r'
    decidable_of_iff' (char c ⊆ r') (by
      simp [star_matches_iff']
      constructor
      · intro ⟨l, hl, heq⟩
        rw [String.join_eq_singleton_iff] at heq
        subst heq
        simp at hl
        exact hl
        · exact fun sᵢ hsᵢ => (hl sᵢ hsᵢ).right
      · intro hc
        exists [String.singleton c]
        simp [hc]
    )

end Regex
