import Direct300.Schedule

namespace Direct300.S7850

def slice : Slice := ⟨27105525577, 27108823322, 91392177168, 91403821117, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206110 := by decide +kernel

def plan : Schedule 27105525577 27108823322 91392177168 91403821117 :=
  .leaf slice bounds.1

end Direct300.S7850
