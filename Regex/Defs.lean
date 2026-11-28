/-
  This file contains all of the basic definitions for regular expressions, including the
  `Regex` type (represented as an algebraic datatype as a tree)
-/

/--
  The type of regular expressions, which are represented as a syntax tree of
  various operations which define a regular expression.
-/
inductive Regex where
  /--
    The language which matches only the string containing a single character
  -/
  | char  : Char → Regex
  /-- the Kleene star of a language -/
  | star  : Regex → Regex
  /-- Matches either the left or right regex -/
  | union : Regex → Regex → Regex
  /--
    The language which matches every a concatenation of
    a string from the first language with a string from
    the second language.
  -/
  | concat: Regex → Regex → Regex
  /-- The language which only contains the empty string `ε` -/
  | null  : Regex
  /-- The language containing no strings -/
  | empty : Regex
  deriving DecidableEq


namespace Regex

instance : Inhabited Regex where
  default := Regex.null

@[simp]
def join: List Regex → Regex
| [] => null
| [r] => r
| r :: rs => concat r (join rs)

def lunion : List Regex → Regex
| [] => empty
| [r] => r
| r :: rs => union r (lunion rs)

abbrev plus (r: Regex): Regex := Regex.concat r (Regex.star r)

abbrev maybe (r: Regex): Regex := Regex.union Regex.null r

-- TODO: This wildcard only matches the upper and lower case latin alphabet.
@[simp]
def wildcard: Regex :=
  "qwertyuiopasdfghjklzxcvbnmQWERTYUIOPASDFGHJKLZXCVBNM".toList.foldl (fun r c =>
    Regex.union r (Regex.char c)
  ) (Regex.char 'q')


/--
  Type that helps the printer for regular expressions know the context of how to
  convert the `Regex` into a string.
-/
inductive PrintCtx where
  | in_concat : PrintCtx
  | in_union : PrintCtx
  | in_star : PrintCtx
deriving DecidableEq

/--
  Print a string as a regular expression, given the context of the expression
  it may slightly change a good way to format it.
-/
def toString_in_ctx : Regex → PrintCtx → String
  | char c, _ => String.singleton c
  | null, .in_concat => ""
  | null, _ => "ε"
  | empty, _ => "∅"
  | star r, _ => (r.toString_in_ctx .in_star) ++ "*"
  | union r₁ r₂, .in_union => r₁.toString_in_ctx .in_union ++ "|" ++ r₂.toString_in_ctx .in_union
  | union r₁ r₂, _ => "(" ++ r₁.toString_in_ctx .in_union ++ "|" ++ r₂.toString_in_ctx .in_union ++ ")"
  | concat r₁ r₂, .in_star => "(" ++ r₁.toString_in_ctx .in_concat ++ r₂.toString_in_ctx .in_concat ++ ")"
  | concat r₁ r₂, _ => r₁.toString_in_ctx .in_concat ++ r₂.toString_in_ctx .in_concat


instance : ToString Regex where
  toString r := toString_in_ctx r .in_concat


/--
  The regular language which only accepts one string.
-/
def string (s: String): Regex :=
  Regex.join (s.toList.map Regex.char)

-- Add a coercion to convert strings into regexes automatically
instance : Coe String Regex where
  coe := Regex.string

/--
 Returns `true` iff the empty string is part of the language.
-/
@[simp]
def isNullable : Regex → Bool
  | .char _ => false
  | .star _ => true
  | .union r₁ r₂ => r₁.isNullable || r₂.isNullable
  | .null => true
  | .concat r₁ r₂ => r₁.isNullable && r₂.isNullable
  | .empty => false

/--
  Determines if the language is empty or not
-/
@[simp]
def isEmpty : Regex → Bool
  | .empty => true
  | .concat r₁ r₂ => r₁.isEmpty || r₂.isEmpty
  | .union r₁ r₂ => r₁.isEmpty && r₂.isEmpty
  | _ => false


/--
  determines if the language is either the empty language
  or the language that only accepts an empty string.
  i.e. `r ⊆ null`
-/
@[simp]
def isSubNull: Regex → Bool
  | .empty => true
  | .char _ => false
  | .null => true
  | .concat r₁ r₂ => r₁.isEmpty || r₂.isEmpty
    || (r₁.isSubNull && r₂.isSubNull)
  | .union r₁ r₂ => r₁.isSubNull && r₂.isSubNull
  | .star r => r.isSubNull
  --| .not r => sorry
  --| .wildcard => false

/--
  Returns `true` when the string `"c"` is a member of the
  language.
-/
def has_char (c: Char): Regex → Bool
  | empty => false
  | char c' => c == c'
  | null => false
  | union r₁ r₂ => r₁.has_char c || r₂.has_char c
  | concat r₁ r₂ => (r₁.has_char c && r₂.isNullable) || (r₁.isNullable && r₁.has_char c)
  | star r => r.has_char c

/--
  Converts a regex into the opposite regex which matches
  the reverse of any string that is matched by the original regex.
-/
def mirror: Regex → Regex
| null => null
| char c => char c
| empty => empty
| concat r₁ r₂ => concat (mirror r₂) (mirror r₁)
| union r₁ r₂ => union (mirror r₁) (mirror r₂)
| star r => star (mirror r)


-- /--
--   Returns the intersection of two languages.
--   Unfortunately I have no idea how to write laws to compute
--   `r ∩ concat r₁ r₂` or `r ∩ star r'`
-- -/
-- def inter: Regex → Regex → Regex
--   | r, empty => empty
--   | r, null => if r.isNullable then null else empty
--   | r, concat r₁ r₂ => sorry
--   | r, star r' => sorry
--   | r, char c => if r.has_char c then char c else empty
--   | r, union r₁ r₂ => union (inter r r₁) (inter r r₂)


-- The rest of this file is kinda irrelevant.

/--
  Returns the maximum length of a string that matches
  this language, or `none` if such a number does not exist
-/
def max_length? : Regex → Option Nat
  | empty => none
  | null => some 0
  | char _ => some 1
  | star _ => none
  | union r₁ r₂ => do
    match r₁.max_length?, r₂.max_length? with
    | none, _
    | some _, none => none
    | some m₁, some m₂ => max m₁ m₂
  | concat r₁ r₂ => do
    let m₁ ← r₁.max_length?
    let m₂ ← r₂.max_length?
    return m₁ + m₂

/--
  Returns the minimum length of strings that match the language, or `none`
  if the language is empty.
-/
def min_length? : Regex → Option Nat
  | empty => none
  | null => some 0
  | char _ => some 1
  | star _ => some 0
  | union r₁ r₂ => match r₁.min_length?, r₂.min_length? with
    | none, none => none
    | some m, none
    | none, some m => m
    | some m₁, some m₂ => min m₁ m₂
  | concat r₁ r₂ => do
    let m₁ ← r₁.min_length?
    let m₂ ← r₂.min_length?
    return m₁ + m₂


/--
  Destructs a regex into a list of the regexes that when concatenated
  create the original regex again
-/
def unjoin : Regex → List Regex
| concat r₁ r₂ => unjoin r₁ ++ unjoin r₂
| r => [r]

@[simp]
theorem unjoin_neq_empty {r: Regex} : r.unjoin ≠ [] := by
  intro heq
  induction r <;> simp_all [unjoin]

/--
  Uses associativity to convert all `concat` nodes to one side to lower complexity
  of the expression. Does not recursively apply this process to subnodes.
-/
def fix_concat (r: Regex): Regex := join (unjoin r)

def ununion : Regex → List Regex
| union r₁ r₂ => ununion r₁ ++ ununion r₂
| r => [r]

@[simp]
theorem ununion_neq_empty {r: Regex}: r.ununion ≠ [] := by
  intro heq
  induction r <;> simp_all [ununion]

/--
  Uses associativity to convert all `union` nodes to one side to lower complexity
  of the expression. Does not recursively apply this process to subnodes.
-/
def fix_union (r: Regex): Regex := lunion (ununion r)

end Regex
