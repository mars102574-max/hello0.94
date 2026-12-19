import Direct300.Schedule

namespace Direct300.S6440

def slice : Slice := ⟨22436424724, 22439750811, 74974208506, 74985852457, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207881 := by decide +kernel

def plan : Schedule 22436424724 22439750811 74974208506 74985852457 :=
  .leaf slice bounds.1

end Direct300.S6440
