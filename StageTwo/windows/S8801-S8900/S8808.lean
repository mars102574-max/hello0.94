import Direct300.Schedule

namespace Direct300.S8808

def slice : Slice := ⟨30256819505, 30260100983, 102547080699, 102558724648, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205093 := by decide +kernel

def plan : Schedule 30256819505 30260100983 102547080699 102558724648 :=
  .leaf slice bounds.1

end Direct300.S8808
