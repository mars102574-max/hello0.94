import Direct300.Schedule

namespace Direct300.S6092

def slice : Slice := ⟨21277558067, 21280892191, 70922114115, 70933758063, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208383 := by decide +kernel

def plan : Schedule 21277558067 21280892191 70922114115 70933758063 :=
  .leaf slice bounds.1

end Direct300.S6092
