import Direct300.Schedule

namespace Direct300.S9144

def slice : Slice := ⟨31358509901, 31361786123, 106459447701, 106471091648, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204764 := by decide +kernel

def plan : Schedule 31358509901 31361786123 106459447701 106471091648 :=
  .leaf slice bounds.1

end Direct300.S9144
