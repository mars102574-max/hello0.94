import Direct300.Schedule

namespace Direct300.S8857

def slice : Slice := ⟨30417593193, 30420873891, 103117634222, 103129278170, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205044 := by decide +kernel

def plan : Schedule 30417593193 30420873891 103117634222 103129278170 :=
  .leaf slice bounds.1

end Direct300.S8857
