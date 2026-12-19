import Direct300.Schedule

namespace Direct300.S7952

def slice : Slice := ⟨27441802858, 27445098772, 92579860008, 92591503959, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205995 := by decide +kernel

def plan : Schedule 27441802858 27445098772 92579860008 92591503959 :=
  .leaf slice bounds.1

end Direct300.S7952
