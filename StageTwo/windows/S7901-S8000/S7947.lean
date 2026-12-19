import Direct300.Schedule

namespace Direct300.S7947

def slice : Slice := ⟨27425323024, 27428619026, 92521640262, 92533284210, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206001 := by decide +kernel

def plan : Schedule 27425323024 27428619026 92521640262 92533284210 :=
  .leaf slice bounds.1

end Direct300.S7947
