import Direct300.Schedule

namespace Direct300.S0859

def slice : Slice := ⟨3290393434, 3294033720, 9989972409, 10001604382, 11631973⟩

theorem bounds : slice.Valid ∧ slice.pages = 227518 := by decide +kernel

def plan : Schedule 3290393434 3294033720 9989972409 10001604382 :=
  .leaf slice bounds.1

end Direct300.S0859
