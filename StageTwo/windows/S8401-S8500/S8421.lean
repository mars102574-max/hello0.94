import Direct300.Schedule

namespace Direct300.S8421

def slice : Slice := ⟨28985669650, 28988957457, 98040872278, 98052516227, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205488 := by decide +kernel

def plan : Schedule 28985669650 28988957457 98040872278 98052516227 :=
  .leaf slice bounds.1

end Direct300.S8421
