import Direct300.Schedule

namespace Direct300.S7969

def slice : Slice := ⟨27497830963, 27501126574, 92777807149, 92789451100, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205976 := by decide +kernel

def plan : Schedule 27497830963 27501126574 92777807149 92789451100 :=
  .leaf slice bounds.1

end Direct300.S7969
