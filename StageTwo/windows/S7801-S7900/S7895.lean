import Direct300.Schedule

namespace Direct300.S7895

def slice : Slice := ⟨27253906239, 27257203173, 91916154892, 91927798841, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206059 := by decide +kernel

def plan : Schedule 27253906239 27257203173 91916154892 91927798841 :=
  .leaf slice bounds.1

end Direct300.S7895
