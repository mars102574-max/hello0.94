import Direct300.Schedule

namespace Direct300.S4905

def slice : Slice := ⟨17301845826, 17305211675, 57100746170, 57112390121, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210366 := by decide +kernel

def plan : Schedule 17301845826 17305211675 57100746170 57112390121 :=
  .leaf slice bounds.1

end Direct300.S4905
