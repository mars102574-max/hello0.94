import Direct300.Schedule

namespace Direct300.S8222

def slice : Slice := ⟨28331059692, 28334350877, 95723726348, 95735370297, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205700 := by decide +kernel

def plan : Schedule 28331059692 28334350877 95723726348 95735370297 :=
  .leaf slice bounds.1

end Direct300.S8222
