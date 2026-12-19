import Direct300.Schedule

namespace Direct300.S6492

def slice : Slice := ⟨22609351583, 22612676509, 75579693876, 75591337825, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207808 := by decide +kernel

def plan : Schedule 22609351583 22612676509 75579693876 75591337825 :=
  .leaf slice bounds.1

end Direct300.S6492
