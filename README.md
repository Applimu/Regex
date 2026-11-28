# About

This project contains a model for [regular expressions](https://en.wikipedia.org/wiki/Regular_expression) and matching regexes to strings. It is based on the use of the [Brzozowski derivative](https://en.wikipedia.org/wiki/Brzozowski_derivative), which provides a method to convert regular expressions into DFAs by repeatedly "deriving" the regular expression and deciding whether a certain expression contains the empty string.

## Project structure:
- `String.lean` - Defines some helper functions to deal with `String`s.
- `Defs.lean` - Defines a `Regex` as a syntax tree of basic operations of regular expressions.
- `Matching.lean` - Defines the relation `Matches: Regex → String → Prop` and proves everything necessary about it.
- `Simp.lean` - Contains a formally verified simplifier (`Regex.simp`) that converts one regular expression into another of less complexity.
- `Parsing.lean` - Contains a simple parser for parsing strings as regular expressions
- `Basic.lean` - Defines the derivative, proves some properties about it, and also creates the 
    function that matches a string against a regular expression by repeated differentiation.



# Running

To try this project using the command line, run `lake exe regex` in the terminal. </br>
It will first ask you for a regular expression, input whatever kind of regular expression you want.
Then it will repeatedly ask you for strings to match this regular expression against. Keep going
as you see fit, and then just use `^C` to exit. Restart the program to test it against a different
regular expression.
```
> lake exe regex

Input regex: How (have|has) your (days?|nights?) been\?
Now matching strings against the regex: how (have|has) your (day(ε|s)|night(ε|s)) been?
How has your day been?
String matches!
Derivative: 

blah
String doesn't match :(
derivative: ∅

^C
```

Alternatively, you could use Lean's powerful LSP and define a regex `r` in `Main.lean`, and then do `#eval r.match_full "[example string]"` to see if it matches or not.

```lean4
-- in Main.lean:
def r: Regex := (parseRegex "court|cat?|kit").get!

#eval r.match_full "court" -- true
#eval r.match_full "ca"    -- true
#eval r.match_full "long"  -- false
#eval r.match_full "kite"  -- false
```

# Syntax

The syntax for regular expressions is basically what you expect. The expressions contain syntax for union `|`, brackets `[abc]`, kleene star `*`, optional `?`, and nonempty kleene star `+`. Parentheses also group characters together, and one can use `\` before any special character to escape it.
All of the following are all examples of valid regexes:
```
[abc]*d   -- matches "abbabacd" and "caaacbad"
eenie|meenie|miny|moe 
code?    -- matches "code" and "cod"
(kitty)+ -- matches "kitty", "kittykitty", "kittykittykitty", but not "".
```

# What else is next?

There are several things that could be added to this project in the future:
- A model of DFAs to prove that this creates a mapping from regular expressions to DFAs.
- Better pretty printing for regular expressions
- Better error handling and messages for parsing regular expressions
- Two types for regular expressions: One for proving theorems and another for fast computation with a smaller memory footprint.