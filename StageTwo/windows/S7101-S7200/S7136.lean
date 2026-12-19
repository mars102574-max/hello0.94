import Direct300.Schedule

namespace Direct300.S7136

def slice : Slice := ⟨24746160171, 24749471508, 83078397294, 83090041245, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206959 := by decide +kernel

def plan : Schedule 24746160171 24749471508 83078397294 83090041245 :=
  .leaf slice bounds.1

end Direct300.S7136
