import Direct300.Schedule

namespace Direct300.S6473

def slice : Slice := ⟨22546173764, 22549499112, 75358458839, 75370102786, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207835 := by decide +kernel

def plan : Schedule 22546173764 22549499112 75358458839 75370102786 :=
  .leaf slice bounds.1

end Direct300.S6473
