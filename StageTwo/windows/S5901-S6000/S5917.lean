import Direct300.Schedule

namespace Direct300.S5917

def slice : Slice := ⟨20693715787, 20697054144, 68884422969, 68896066918, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208648 := by decide +kernel

def plan : Schedule 20693715787 20697054144 68884422969 68896066918 :=
  .leaf slice bounds.1

end Direct300.S5917
