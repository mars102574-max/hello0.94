import Direct300.Schedule

namespace Direct300.S1987

def slice : Slice := ⟨7309571966, 7313077040, 23121174708, 23132819720, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219068 := by decide +kernel

def plan : Schedule 7309571966 7313077040 23121174708 23132819720 :=
  .leaf slice bounds.1

end Direct300.S1987
