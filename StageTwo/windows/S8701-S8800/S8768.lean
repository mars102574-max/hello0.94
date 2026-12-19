import Direct300.Schedule

namespace Direct300.S8768

def slice : Slice := ⟨30125547275, 30128829393, 102081322723, 102092966672, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205133 := by decide +kernel

def plan : Schedule 30125547275 30128829393 102081322723 102092966672 :=
  .leaf slice bounds.1

end Direct300.S8768
