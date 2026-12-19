import Direct300.Schedule

namespace Direct300.S7936

def slice : Slice := ⟨27389065817, 27392362016, 92393556820, 92405200769, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206013 := by decide +kernel

def plan : Schedule 27389065817 27392362016 92393556820 92405200769 :=
  .leaf slice bounds.1

end Direct300.S7936
