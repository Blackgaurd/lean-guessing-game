import LeanGuessingGame

def readLine : IO String := do
  let stdin <- IO.getStdin
  let line <- stdin.getLine
  return line

partial def ask (guess : Int) : IO Answer := do
  IO.print s!"is your number {guess}? [yes/higher/lower]\n>>> "
  readLine >>= fun line => match line.trimAscii.toString with
  | "yes" => return .yes
  | "higher" => return .higher
  | "lower" => return .lower
  | _ => do IO.println "try again"; ask guess

def game (low: Int) (high: Int) : IO Unit := do
  let answer <- solve low high ask
  let out := match answer with
  | none => "you cheater"
  | some x => s!"your number is {x}"
  IO.println out

def main (args: List String) : IO Unit := do
  match args with
  | minStr :: maxStr :: _ => game minStr.toInt! maxStr.toInt!
  | _ => IO.println "usage: lean-guessing-game <low> <high>"
