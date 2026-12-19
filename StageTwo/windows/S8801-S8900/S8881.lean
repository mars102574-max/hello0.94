import Direct300.Schedule

namespace Direct300.S8881

def slice : Slice := ⟨30496325575, 30499605893, 103397089007, 103408732956, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205020 := by decide +kernel

def plan : Schedule 30496325575 30499605893 103397089007 103408732956 :=
  .leaf slice bounds.1

end Direct300.S8881
