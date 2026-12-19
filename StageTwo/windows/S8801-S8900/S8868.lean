import Direct300.Schedule

namespace Direct300.S8868

def slice : Slice := ⟨30453680001, 30456960525, 103245717666, 103257361615, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205033 := by decide +kernel

def plan : Schedule 30453680001 30456960525 103245717666 103257361615 :=
  .leaf slice bounds.1

end Direct300.S8868
