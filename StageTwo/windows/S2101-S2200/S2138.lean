import Direct300.Schedule

namespace Direct300.S2138

def slice : Slice := ⟨7837950553, 7841443949, 24879571132, 24891216141, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218338 := by decide +kernel

def plan : Schedule 7837950553 7841443949 24879571132 24891216141 :=
  .leaf slice bounds.1

end Direct300.S2138
