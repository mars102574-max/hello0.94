import Direct300.Schedule

namespace Direct300.S1337

def slice : Slice := ⟨5011780487, 5015350075, 15551918582, 15563563592, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223100 := by decide +kernel

def plan : Schedule 5011780487 5015350075 15551918582 15563563592 :=
  .leaf slice bounds.1

end Direct300.S1337
