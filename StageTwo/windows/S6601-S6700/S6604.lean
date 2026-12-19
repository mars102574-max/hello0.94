import Direct300.Schedule

namespace Direct300.S6604

def slice : Slice := ⟨22981606020, 22984928480, 76883816210, 76895460159, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207654 := by decide +kernel

def plan : Schedule 22981606020 22984928480 76883816210 76895460159 :=
  .leaf slice bounds.1

end Direct300.S6604
