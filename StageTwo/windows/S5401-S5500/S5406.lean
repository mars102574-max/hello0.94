import Direct300.Schedule

namespace Direct300.S5406

def slice : Slice := ⟨18984495654, 18987847193, 62934364823, 62946008771, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209472 := by decide +kernel

def plan : Schedule 18984495654 18987847193 62934364823 62946008771 :=
  .leaf slice bounds.1

end Direct300.S5406
