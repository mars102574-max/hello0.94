import Direct300.Schedule

namespace Direct300.S1581

def slice : Slice := ⟨5879306677, 5882848687, 18393300880, 18404945890, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221376 := by decide +kernel

def plan : Schedule 5879306677 5882848687 18393300880 18404945890 :=
  .leaf slice bounds.1

end Direct300.S1581
