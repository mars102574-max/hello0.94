import Direct300.Schedule

namespace Direct300.S7338

def slice : Slice := ⟨25414647185, 25417954532, 85430475074, 85442119024, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206710 := by decide +kernel

def plan : Schedule 25414647185 25417954532 85430475074 85442119024 :=
  .leaf slice bounds.1

end Direct300.S7338
