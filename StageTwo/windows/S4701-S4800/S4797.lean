import Direct300.Schedule

namespace Direct300.S4797

def slice : Slice := ⟨16938155452, 16941524593, 55843199635, 55854843584, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210572 := by decide +kernel

def plan : Schedule 16938155452 16941524593 55843199635 55854843584 :=
  .leaf slice bounds.1

end Direct300.S4797
