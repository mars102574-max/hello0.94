import Direct300.Schedule

namespace Direct300.S7951

def slice : Slice := ⟨27438506927, 27441802858, 92568216060, 92579860008, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205996 := by decide +kernel

def plan : Schedule 27438506927 27441802858 92568216060 92579860008 :=
  .leaf slice bounds.1

end Direct300.S7951
