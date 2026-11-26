inductive Answer where
  | yes | higher | lower

def solve [Monad m] (low: Int) (high: Int) (ask: Int -> m Answer) : m (Option Int) :=
  if low = high then return some low
  else if low > high then return none
  else
    let guess := (low + high) / 2
    ask guess >>= fun resp => match resp with
    | Answer.yes => return some guess
    | Answer.higher => solve (guess + 1) high ask
    | Answer.lower => solve low (guess - 1) ask
termination_by (high - low).toNat

def honest (guess : Int) (answer : Int) : Answer :=
  if guess = answer then .yes
  else if guess < answer then .higher
  else .lower

theorem solve_correct (low : Int) (high : Int) (answer: Int) (hlow : low <= answer) (hhigh : answer <= high) :
  solve (m := Id) low high (fun guess => pure (honest guess answer)) = some answer := by
  induction low, high using solve.induct with
  | case1 low => rw [solve]; simp; show some low = some answer; congr; omega
  | case2 low high hne hgt => omega
  | case3 low high hne hle guess ih1 ih2 =>
    rw [solve]
    simp only [hne, hle, ite_false]
    rcases Int.lt_trichotomy guess answer with h | h | h
    · simp [guess] at h ih1
      simp [honest, h, Int.ne_of_lt h]
      exact ih1 (by omega) hhigh
    · simp [guess] at h
      simp [honest, h]
      rfl
    · simp [guess] at h ih2
      simp [honest, Int.ne_of_gt h, Int.not_lt.mpr (Int.le_of_lt h)]
      exact ih2 hlow (by omega)
