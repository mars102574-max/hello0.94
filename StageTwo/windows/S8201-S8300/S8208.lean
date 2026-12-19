import Direct300.Schedule

namespace Direct300.S8208

def slice : Slice := ⟨28284981292, 28288272718, 95560711058, 95572355006, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205715 := by decide +kernel

def plan : Schedule 28284981292 28288272718 95560711058 95572355006 :=
  .leaf slice bounds.1

end Direct300.S8208
