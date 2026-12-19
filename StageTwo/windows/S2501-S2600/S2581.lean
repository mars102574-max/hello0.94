import Direct300.Schedule

namespace Direct300.S2581

def slice : Slice := ⟨9378742900, 9382206623, 30038310310, 30049955320, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216483 := by decide +kernel

def plan : Schedule 9378742900 9382206623 30038310310 30049955320 :=
  .leaf slice bounds.1

end Direct300.S2581
