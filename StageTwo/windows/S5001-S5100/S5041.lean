import Direct300.Schedule

namespace Direct300.S5041

def slice : Slice := ⟨17759327448, 17762689260, 58684323290, 58695967238, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210114 := by decide +kernel

def plan : Schedule 17759327448 17762689260 58684323290 58695967238 :=
  .leaf slice bounds.1

end Direct300.S5041
