/-
  This file contains all the code for reading a raw string and parsing
  it as a regular expression.

  In the future I could probably refactor this into a `Parser` monad pattern but this
  is all I really need.
-/
import Regex.Defs
import Regex.Basic


/--
  A token for parsing regular expressions.
-/
inductive Token where
/-- Represents a literal character -/
| lit : Char → Token
/-- Contains a list of tokens surrounded by parentheses -/
| parens: List Token → Token
/-- Contains a list of chracters surrounded by brackets -/
| brackets: List Char → Token
/-- The `|` symbol -/
| or : Token
/-- The `*` symbol -/
| star: Token
/-- The `+` symbol -/
| plus: Token
/-- The `.` symbol for wildcards -/
| dot: Token
/-- The `?` symbol -/
| question: Token

instance : ToString Token :=
  ToString.mk this
  where this := fun
    | Token.star => "*"
    | Token.lit c => String.singleton c
    | Token.or => "|"
    | Token.parens l =>
      "(" ++  String.join (l.map this) ++ ")"
    | Token.plus => "+"
    | Token.dot => "."
    | Token.question => "?"
    | Token.brackets l => "[" ++ String.ofList l ++ "]"

/--
  Returns the index of the first `)` which is not matched by a
  corresponding `(` earlier in the list of characters.
-/
def index_of_first_unmatched_closing_paren (l: List Char): Option Nat :=
  go 0 l
  where go
  | _, [] => none
  | 0, ')':: _ => some 0
  | depth, '(' :: xs => Option.map (· + 1) <| go (depth + 1) xs
  | depth + 1, ')' :: xs => Option.map (· + 1) <| go depth xs
  | depth, _ :: xs => Option.map (· + 1) <| go depth xs

/--
  Returns the index of the first `]` which is not matched by a
  corresponding `[` earlier in the list of characters.
-/
def index_of_first_unmatched_closing_bracket (l: List Char): Option Nat :=
  go 0 l
  where go
  | _, [] => none
  | 0, ']':: _ => some 0
  | depth, '[' :: xs => Option.map (· + 1) <| go (depth + 1) xs
  | depth + 1, ']' :: xs => Option.map (· + 1) <| go depth xs
  | depth, _ :: xs => Option.map (· + 1) <| go depth xs

/--
  Converts a raw string of a regular expression to a list of the key tokens.
  Returns `none` when it reaches any kind of syntax error.
-/
partial def tokenize (s: String): Option (List Token) :=
  go s.toList
  where go: List Char → Option (List Token)
  | [] => some []

  -- escape sequences:
  | '\\'::'\\'::cs => Option.map (Token.lit '\\' ::·) <| go cs
  | '\\'::')'::cs => Option.map (Token.lit ')' ::·) <| go cs
  | '\\'::'('::cs => Option.map (Token.lit '(' ::·) <| go cs
  | '\\'::'?'::cs => Option.map (Token.lit '?':: ·) <| go cs
  | '\\'::'+'::cs => Option.map (Token.lit '+':: ·) <| go cs
  | '\\'::'*'::cs => Option.map (Token.lit '*':: ·) <| go cs
  | '\\'::'.'::cs => Option.map (Token.lit '.':: ·) <| go cs
  | '\\'::'|'::cs => Option.map (Token.lit '|':: ·) <| go cs
  | '\\'::']'::cs => Option.map (Token.lit ']':: ·) <| go cs
  | '\\'::'['::cs => Option.map (Token.lit '[':: ·) <| go cs

  -- special characters
  | '*':: cs => Option.map (Token.star :: ·) <| go cs
  | '+':: cs => Option.map (Token.plus :: ·) <| go cs
  | '.':: cs => Option.map (Token.dot :: ·) <| go cs
  | '?':: cs => Option.map (Token.question :: ·) <| go cs
  | '|'::cs => Option.map (Token.or :: ·) <| go cs

  -- brackets
  | '(':: cs => do
    let idx ← index_of_first_unmatched_closing_paren cs
    let ⟨inside, outside⟩ := cs.splitAt idx
    match outside with
    | _ :: outside => do
      let pinside ← go inside
      let poutside ← go outside
      Token.parens pinside :: poutside
    | [] => unreachable! none
  | ')' :: _ => none
  | '[':: cs => do
    let idx ← index_of_first_unmatched_closing_bracket cs
    let ⟨inside, outside⟩ := cs.splitAt idx
    match outside with
    | _ :: outside => do
      let poutside ← go outside
      Token.brackets inside :: poutside
    | [] => unreachable! none
  | ']' :: _ => none

  -- generic characters
  | c :: cs => Option.map (Token.lit c :: ·) <| go cs




/--
  Parse a string as a regular expression. If there are any syntax
  errors, returns `none`. Otherwise returns the inputted regex,
  simplified according to `Regex.simp`.
-/
partial def parseRegex (s: String) : Option Regex := do
  let tokenized ← tokenize s
  let performed ← go Regex.null none tokenized
  return Regex.simp performed

  where go (prev: Regex): Option Regex → List Token → Option Regex
  | some r, [] => prev ++ r
  | none,   [] => prev
  | some last, Token.star :: rest => go prev (Regex.star last) rest
  | none,      Token.star :: _ => none
  | some last, Token.plus :: rest => go prev (Regex.plus last) rest
  | none,      Token.plus :: _ => none
  | some last, Token.question :: rest => go prev (Regex.maybe last) rest
  | none,      Token.question :: _ => none
  | some last, Token.lit c :: rest => go (prev ++ last) (Regex.char c) rest
  | none,      Token.lit c :: rest => go prev (Regex.char c) rest
  | some last, Token.dot :: rest => go (prev ++ last) (Regex.wildcard) rest
  | none,      Token.dot :: rest => go prev (Regex.wildcard) rest
  | immediate_last, (Token.parens inside) :: rest => do
    let pinside ← go (Regex.null) none inside
    match immediate_last with
    | some last => go (prev ++ last) (some pinside) rest
    | none => go prev pinside rest
  | immediate_last, (Token.brackets inside) :: rest => do
    let pinside ← Regex.simp <| inside.foldl (fun r c => Regex.union r (Regex.char c)) Regex.empty
    match immediate_last with
    | some last => go (prev ++ last) (some pinside) rest
    | none => go prev pinside rest
  | some last, Token.or :: rest => Option.map (Regex.union (prev ++ last)) (go Regex.null none rest)
  | none,      Token.or :: rest => Option.map (Regex.union prev) (go Regex.null none rest)
