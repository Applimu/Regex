# About

This project contains a model for regular expressions and matching regexes to strings. It is based on the use of the [Brzozowski derivative](https://en.wikipedia.org/wiki/Brzozowski_derivative), which provides a method to convert regular expressions into DFAs by finding different expressions and deciding whether a certain expression contains the empty string.

The main definitions are the `Regex` type in in `Regex/Defs.lean`, and the `Matches` proposition
in `Regex.Matches.lean`.

# Running

To run this project first install Lean 4, then run `lake exe regex` in the terminal. </br>
It will first ask you for a regular expression, input whatever kind of regular expression you want.
Then it will repeatedly ask you for strings to match this regular expression against. Keep going
as you see fit, and then just use `^C` to exit.

Alternatively, you could define a regex `r` in `Main.lean`, and then do `#eval r.matchs "[example string]"` to see if it matches or not.

# WIP

This is still somewhat work in progress right now. The main hurdle I need to deal with right now is that `Regex.simp` is coded in a way that makes it very difficult to prove that it does not modify the regular language in any way when simplifying. Once I refactor that it will be fairly simple to fully verify that this is a correct program.

In the future this could be expanded to add a model of deterministic finite automata, and I could add some better pretty printing for regular expressions.