import Direct300.Schedule

namespace Direct300.S4738

def slice : Slice := ⟨16739321259, 16742692233, 55156206618, 55167850568, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210686 := by decide +kernel

def plan : Schedule 16739321259 16742692233 55156206618 55167850568 :=
  .leaf slice bounds.1

end Direct300.S4738
