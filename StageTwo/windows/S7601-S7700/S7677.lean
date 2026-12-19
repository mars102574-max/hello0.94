import Direct300.Schedule

namespace Direct300.S7677

def slice : Slice := ⟨26534741303, 26538042214, 89377773923, 89389417871, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206307 := by decide +kernel

def plan : Schedule 26534741303 26538042214 89377773923 89389417871 :=
  .leaf slice bounds.1

end Direct300.S7677
