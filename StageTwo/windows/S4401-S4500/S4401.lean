import Direct300.Schedule

namespace Direct300.S4401

def slice : Slice := ⟨15601474064, 15604856006, 51232195669, 51243839618, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211372 := by decide +kernel

def plan : Schedule 15601474064 15604856006 51232195669 51243839618 :=
  .leaf slice bounds.1

end Direct300.S4401
