import Direct300.Schedule

namespace Direct300.S8750

def slice : Slice := ⟨30066466406, 30069748813, 101871731636, 101883375586, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205151 := by decide +kernel

def plan : Schedule 30066466406 30069748813 101871731636 101883375586 :=
  .leaf slice bounds.1

end Direct300.S8750
