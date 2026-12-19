import Direct300.Schedule

namespace Direct300.S7698

def slice : Slice := ⟨26604056558, 26607357081, 89622296861, 89633940810, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206283 := by decide +kernel

def plan : Schedule 26604056558 26607357081 89622296861 89633940810 :=
  .leaf slice bounds.1

end Direct300.S7698
