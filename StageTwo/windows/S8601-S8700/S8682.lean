import Direct300.Schedule

namespace Direct300.S8682

def slice : Slice := ⟨29843224901, 29846508406, 101079943075, 101091587024, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205220 := by decide +kernel

def plan : Schedule 29843224901 29846508406 101079943075 101091587024 :=
  .leaf slice bounds.1

end Direct300.S8682
