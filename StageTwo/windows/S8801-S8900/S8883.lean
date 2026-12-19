import Direct300.Schedule

namespace Direct300.S8883

def slice : Slice := ⟨30502886195, 30506166481, 103420376906, 103432020854, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205018 := by decide +kernel

def plan : Schedule 30502886195 30506166481 103420376906 103432020854 :=
  .leaf slice bounds.1

end Direct300.S8883
