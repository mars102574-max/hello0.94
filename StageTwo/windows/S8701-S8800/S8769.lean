import Direct300.Schedule

namespace Direct300.S8769

def slice : Slice := ⟨30128829393, 30132111495, 102092966672, 102104610621, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205132 := by decide +kernel

def plan : Schedule 30128829393 30132111495 102092966672 102104610621 :=
  .leaf slice bounds.1

end Direct300.S8769
