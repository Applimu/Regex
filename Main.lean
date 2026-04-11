import Regex.Parsing

def main: IO Unit := do
  let stdin ← IO.getStdin
  IO.print "\n\n\nInput regex: "
  let input ← stdin.getLine
  let regex := (parseRegex input.trimAscii.toString).get!
  IO.println ("Now matching strings against the regex: " ++ regex)
  while True do
    let mut input ← stdin.getLine
    let derivative := regex.matchs input.trimAscii.toString
    if Regex.null ⊆ derivative
    then do IO.println "String matches!"
    else do IO.println "String doesn't match :("
    IO.println ("Derivative: " ++ ToString.toString derivative)
