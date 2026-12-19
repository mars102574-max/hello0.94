import Direct300.Schedule

namespace Direct300.S9386

def slice : Slice := ⟨32150913076, 32154185642, 109277283457, 109288927406, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204536 := by decide +kernel

def plan : Schedule 32150913076 32154185642 109277283457 109288927406 :=
  .leaf slice bounds.1

end Direct300.S9386
