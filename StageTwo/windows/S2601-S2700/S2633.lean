import Direct300.Schedule

namespace Direct300.S2633

def slice : Slice := ⟨9558776790, 9562237399, 30643850800, 30655495810, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216289 := by decide +kernel

def plan : Schedule 9558776790 9562237399 30643850800 30655495810 :=
  .leaf slice bounds.1

end Direct300.S2633
