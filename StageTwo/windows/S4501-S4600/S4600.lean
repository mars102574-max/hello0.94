import Direct300.Schedule

namespace Direct300.S4600

def slice : Slice := ⟨16273823658, 16277199017, 53549341602, 53560985549, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210960 := by decide +kernel

def plan : Schedule 16273823658 16277199017 53549341602 53560985549 :=
  .leaf slice bounds.1

end Direct300.S4600
