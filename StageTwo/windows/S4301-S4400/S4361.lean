import Direct300.Schedule

namespace Direct300.S4361

def slice : Slice := ⟨15466165415, 15469549028, 50766427091, 50778072103, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211476 := by decide +kernel

def plan : Schedule 15466165415 15469549028 50766427091 50778072103 :=
  .leaf slice bounds.1

end Direct300.S4361
