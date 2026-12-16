import Regex.Parsing

def main: IO Unit := do
  let stdin ← IO.getStdin
  IO.print "\n\nInput regex: "
  let input ← stdin.getLine

  let opt_regex := parseRegex input.trimAscii.toString
  if h: opt_regex = none then
    IO.println "Parsing failed :("
    return
  else

  let regex := opt_regex.get (Option.isSome_iff_ne_none.mpr h)
  IO.println ("Now matching strings against the regex: " ++ regex)
  while True do
    let mut input ← stdin.getLine
    let derivative := regex.string_derivative input.trimAscii.toString
    if Regex.null ⊆ derivative
    then do IO.println "String matches!\n"
    else do
      IO.println "String doesn't match :("
      IO.println ("Derivative: " ++ ToString.toString derivative ++ "\n")



def r : Regex := Option.get! <| parseRegex "court|cat?|kit"
