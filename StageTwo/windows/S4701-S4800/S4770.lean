import Direct300.Schedule

namespace Direct300.S4770

def slice : Slice := ⟨16847176952, 16850546929, 55528812999, 55540456948, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210624 := by decide +kernel

def plan : Schedule 16847176952 16850546929 55528812999 55540456948 :=
  .leaf slice bounds.1

end Direct300.S4770
