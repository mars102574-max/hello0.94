import Direct300.Schedule

namespace Direct300.S5972

def slice : Slice := ⟨20877289049, 20880626061, 69524840186, 69536484135, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208564 := by decide +kernel

def plan : Schedule 20877289049 20880626061 69524840186 69536484135 :=
  .leaf slice bounds.1

end Direct300.S5972
