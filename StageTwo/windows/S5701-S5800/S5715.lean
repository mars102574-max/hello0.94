import Direct300.Schedule

namespace Direct300.S5715

def slice : Slice := ⟨20018857533, 20022200948, 66532345188, 66543989137, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208964 := by decide +kernel

def plan : Schedule 20018857533 20022200948 66532345188 66543989137 :=
  .leaf slice bounds.1

end Direct300.S5715
