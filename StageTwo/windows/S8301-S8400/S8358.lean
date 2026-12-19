import Direct300.Schedule

namespace Direct300.S8358

def slice : Slice := ⟨28778503937, 28781792804, 97307303466, 97318947416, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205555 := by decide +kernel

def plan : Schedule 28778503937 28781792804 97307303466 97318947416 :=
  .leaf slice bounds.1

end Direct300.S8358
