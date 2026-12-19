import Direct300.Schedule

namespace Direct300.S8024

def slice : Slice := ⟨27679063192, 27682357828, 93418224366, 93429868316, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205915 := by decide +kernel

def plan : Schedule 27679063192 27682357828 93418224366 93429868316 :=
  .leaf slice bounds.1

end Direct300.S8024
