import Direct300.Schedule

namespace Direct300.S5512

def slice : Slice := ⟨19339609077, 19342957774, 64168623458, 64180267408, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209294 := by decide +kernel

def plan : Schedule 19339609077 19342957774 64168623458 64180267408 :=
  .leaf slice bounds.1

end Direct300.S5512
