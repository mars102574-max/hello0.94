import Direct300.Schedule

namespace Direct300.S1275

def slice : Slice := ⟨4790219676, 4793797152, 14829927996, 14841573005, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223593 := by decide +kernel

def plan : Schedule 4790219676 4793797152 14829927996 14841573005 :=
  .leaf slice bounds.1

end Direct300.S1275
