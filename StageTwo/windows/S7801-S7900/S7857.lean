import Direct300.Schedule

namespace Direct300.S7857

def slice : Slice := ⟨27128609413, 27131907032, 91473684814, 91485328765, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206102 := by decide +kernel

def plan : Schedule 27128609413 27131907032 91473684814 91485328765 :=
  .leaf slice bounds.1

end Direct300.S7857
