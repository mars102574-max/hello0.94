import Direct300.Schedule

namespace Direct300.S1244

def slice : Slice := ⟨4679252557, 4682834135, 14468932706, 14480577712, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 223849 := by decide +kernel

def plan : Schedule 4679252557 4682834135 14468932706 14480577712 :=
  .leaf slice bounds.1

end Direct300.S1244
