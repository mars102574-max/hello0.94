import Direct300.Schedule

namespace Direct300.S9126

def slice : Slice := ⟨31299535267, 31302811766, 106249856611, 106261500561, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204782 := by decide +kernel

def plan : Schedule 31299535267 31302811766 106249856611 106261500561 :=
  .leaf slice bounds.1

end Direct300.S9126
