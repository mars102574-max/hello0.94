import Direct300.Schedule

namespace Direct300.S4117

def slice : Slice := ⟨14639519487, 14642911715, 47925044792, 47936689800, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212015 := by decide +kernel

def plan : Schedule 14639519487 14642911715 47925044792 47936689800 :=
  .leaf slice bounds.1

end Direct300.S4117
