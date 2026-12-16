/-
  This file contains basic theorems about strings that are not proved in a convenient manner
  by the standard library.
-/
namespace String

theorem singleton_inj {c₁ c₂: Char}: String.singleton c₁ = String.singleton c₂ → c₁ = c₂ := by
  intro k
  change "".push c₁ = "".push c₂ at k
  obtain ⟨_, rfl⟩ := String.push_inj.mp k
  rfl

@[simp]
theorem singleton_inj' {c₁ c₂: Char}: String.singleton c₁ = String.singleton c₂ ↔ c₁ = c₂ := by
  constructor
  · exact singleton_inj
  · exact congrArg singleton

@[simp]
theorem join_cons_eq : String.join (s :: l) = s ++ String.join l := by
  unfold String.join
  have : Std.Associative (· ++ ·: String → String → String) := ⟨fun a b c => String.append_assoc⟩
  rw [List.foldl_cons, String.empty_append, ← @String.append_empty s, List.foldl_assoc, String.append_empty]

@[simp]
theorem join_empty : String.join [] = "" := rfl

@[simp]
theorem join_eq_empty_iff : String.join l = "" ↔ ∀s ∈ l, s = "" := by
  induction l <;> simp_all

theorem append_eq_append_iff {ws xs ys zs: String}: ws ++ xs = ys ++ zs ↔ (∃ as, ys = ws ++ as ∧ xs = as ++ zs) ∨ ∃ bs, ws = ys ++ bs ∧ zs = bs ++ xs := by
  have hp (p: String → Prop): (∃s: String, p s) ↔ (∃l: List Char, p (ofList l)) := by
    constructor
    · intro ⟨s, ps⟩
      obtain ⟨l, rfl⟩ := String.exists_eq_ofList s
      exists l
    · intro ⟨l, hl⟩
      exists ofList l

  obtain ⟨w, rfl⟩ := String.exists_eq_ofList ws
  obtain ⟨x, rfl⟩ := String.exists_eq_ofList xs
  obtain ⟨y, rfl⟩ := String.exists_eq_ofList ys
  obtain ⟨z, rfl⟩ := String.exists_eq_ofList zs
  simp [← String.ofList_append, String.ofList_inj, hp]
  exact  List.append_eq_append_iff

@[simp]
theorem append_eq_singleton_iff : s₁ ++ s₂ = singleton c ↔ (s₁ = "" ∧ s₂ = singleton c) ∨ (s₁ = singleton c ∧ s₂ = "") := by
  repeat rw [String.ext_iff]
  simp [List.append_eq_singleton_iff]


@[simp]
theorem singleton_eq_append_iff : singleton c = s₁ ++ s₂ ↔ (s₁ = "" ∧ s₂ = singleton c) ∨ (s₁ = singleton c ∧ s₂ = "") := by
  rw [Eq.comm]
  exact append_eq_singleton_iff

@[simp]
theorem join_eq_singleton_iff (all_nonempty: ∀sᵢ ∈ l, sᵢ ≠ "") : join l = singleton c ↔ l = [singleton c] := by
  induction l <;> simp_all
  case cons s l' ih =>
    intro rfl
    simp [List.eq_nil_iff_forall_not_mem]

theorem join_eq_singleton_append_imp (hl: ∀sᵢ ∈ l, sᵢ ≠ ""): String.join l = String.singleton c ++ s → ∃s₀ l', l = (String.singleton c ++ s₀) :: l' ∧ s = s₀ ++ String.join l' := by
  intro heq
  induction l <;> simp_all [String.append_eq_append_iff]
  case cons s' l' ih =>

  obtain ⟨as, ⟨rfl, rfl⟩, heq⟩ | ⟨bs, rfl, rfl⟩ := heq
  · simp at heq
    subst heq
    clear ih
    exists "", l'
    simp_all
  · simp at *
    exists bs, l'

theorem eq_join_toList (s: String) : s = String.join (s.toList.map String.singleton) := by
  apply String.toList_inj.mp
  generalize hl: s.toList = l
  clear hl
  induction l <;> simp
  case cons c l' ih =>
    exact ih

theorem toList_join (l: List String) : (String.join l).toList = List.flatMap String.toList l := by
  induction l
  case nil => simp
  case cons s l' ih =>
    simp [ih]

end String
