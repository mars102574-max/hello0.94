import Direct300.Schedule

namespace Direct300.S5654

def slice : Slice := ⟨19814860797, 19818205777, 65822064275, 65833708225, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209062 := by decide +kernel

def plan : Schedule 19814860797 19818205777 65822064275 65833708225 :=
  .leaf slice bounds.1

end Direct300.S5654
